-- Prove2me | solution 1 for ExPostPrivacy.post_filter_front_certificate
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T05:27:31.579022+00:00
-- url     : https://prove2.me/submissions/121d961e-0e9d-4d49-8f66-9615799d4f43

import Definitions.hex_e9.hex_87.Def_ExPostPrivacy_Filters
open MeasureTheory ProbabilityTheory PrivInfoHier.Main ExPostPrivacy
open scoped ENNReal NNReal ProbabilityTheory

noncomputable section
variable {X R Y : Type} [MeasurableSpace R] [MeasurableSpace Y]

private theorem first_law (P : Process X R Y) (A : RequestStrategy R Y) (x : X) :
    (interLaw P A x).map (fun w => w 0) = roundKernel P A x 0 isEmptyElim := by
  let m := roundKernel P A x 0 isEmptyElim
  let e := MeasurableEquiv.piUnique (fun _ : Finset.Iic (0 : ℕ) => R × Y)
  have hh : (interLaw P A x).map (Preorder.frestrictLe 0) = m.map e.symm := by
    unfold interLaw Kernel.trajMeasure
    rw [Measure.map_comp _ _ (by fun_prop), Kernel.traj_map_frestrictLe,
      Kernel.partialTraj_self, Measure.id_comp]
  have he : e ∘ (Preorder.frestrictLe 0 : Path R Y → _) = fun w => w 0 := by
    funext w
    change w (default : Finset.Iic (0 : ℕ)).val = _
    congr 1
  rw [← he, ← Measure.map_map e.measurable (by fun_prop), hh]
  exact e.symm.map_symm_map

private def roundAvg (P : Process X R Y) (A : RequestStrategy R Y) (x : X)
    (n : ℕ) (F : Path R Y → ℝ≥0∞) (w : Path R Y) :=
  ∫⁻ z, F (Function.update w n z) ∂roundKernel P A x n (fun i => w i.val)

private theorem roundAvg_meas (P : Process X R Y) (A : RequestStrategy R Y) (x : X)
    (n : ℕ) {F : Path R Y → ℝ≥0∞} (hF : Measurable F) :
    Measurable (roundAvg P A x n F) := by
  let h := fun (w : Path R Y) (i : Fin n) => w i.val
  have hh : Measurable h := measurable_pi_lambda _ fun i => measurable_pi_apply _
  let K := (roundKernel P A x n).comap h hh
  have ht : Measurable (fun p : Path R Y × (R × Y) => F (Function.update p.1 n p.2)) :=
    hF.comp measurable_update'
  exact Measurable.lintegral_kernel_prod_right' (κ := K) ht

private theorem round_disintegrate (P : Process X R Y) (A : RequestStrategy R Y) (x : X)
    (n : ℕ) {F : Path R Y → ℝ≥0∞} (hF : Measurable F)
    (hdep : ∀ w w', (∀ i, i ≤ n → w i = w' i) → F w = F w') :
    (∫⁻ w, F w ∂interLaw P A x) =
      ∫⁻ w, roundAvg P A x n F w ∂interLaw P A x := by
  let μ := interLaw P A x
  have hμ : IsProbabilityMeasure μ := by unfold μ interLaw; infer_instance
  cases n with
  | zero =>
    let G := fun z : R × Y => F (fun _ => z)
    have hG : Measurable G := hF.comp (measurable_pi_lambda _ fun _ => measurable_id)
    have hG' : F = fun w => G (w 0) := funext fun w => hdep w _ (fun i hi => by
      rw [Nat.eq_zero_of_le_zero hi])
    have hK (w : Path R Y) : roundAvg P A x 0 F w =
        ∫⁻ z, G z ∂roundKernel P A x 0 isEmptyElim := by
      unfold roundAvg
      rw [show (fun i : Fin 0 => w i.val) = (isEmptyElim : Hist R Y 0) from Subsingleton.elim _ _]
      apply lintegral_congr
      intro z
      exact hdep _ _ (fun i hi => by rw [Nat.eq_zero_of_le_zero hi, Function.update_self])
    have : IsProbabilityMeasure (interLaw P A x) := hμ
    simp_rw [hK]
    rw [lintegral_const, measure_univ, mul_one, ← first_law P A x,
       lintegral_map hG (measurable_pi_apply 0), hG']
  | succ n =>
    let H := Finset.Iic n → R × Y
    let pre : Path R Y → H := Preorder.frestrictLe n
    have hpre : Measurable pre := measurable_pi_lambda _ fun i => measurable_pi_apply _
    let K := stepKernel P A x n
    have he : (μ.map pre) ⊗ₘ K = μ.map (fun w => (pre w, w (n+1))) :=
      Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun _ => R × Y) (κ := stepKernel P A x)
        (μ₀ := roundKernel P A x 0 isEmptyElim) (a := n)
    let fill := fun (p : H × (R × Y)) i => if hi : i ≤ n then
        p.1 ⟨i,Finset.mem_Iic.mpr hi⟩ else p.2
    have hf : Measurable fill := by
      apply measurable_pi_lambda
      intro i
      by_cases hi : i ≤ n
      · simp only [fill,dif_pos hi]
        exact (measurable_pi_apply _).comp measurable_fst
      · simp only [fill,dif_neg hi]
        exact measurable_snd
    let G := F ∘ fill
    have hG : Measurable G := hF.comp hf
    have hval (w : Path R Y) (z : R × Y) : G (pre w,z) = F (Function.update w (n+1) z) := by
      apply hdep
      intro i hi
      by_cases hl : i ≤ n
      · simp only [fill,dif_pos hl,Function.update_of_ne (show i ≠ n+1 by omega)]
        rfl
      · have : i = n+1 := by omega
        subst i
        simp [fill]
    have hEq := Measure.lintegral_compProd (μ := μ.map pre) (κ := K) hG
    rw [he, lintegral_map hG (hpre.prodMk (measurable_pi_apply _)),
      lintegral_map (Measurable.lintegral_kernel_prod_right' (κ := K) hG) hpre] at hEq
    simp_rw [hval,Function.update_eq_self] at hEq
    exact hEq

omit [MeasurableSpace R] [MeasurableSpace Y] in
private theorem admit_congr {g : Gate R Y}
    (hp : ∀ n w w', context n w = context n w' → (g n w ↔ g n w'))
    {n : ℕ} (w v : Path R Y) (he : ∀ i, i < n → w i = v i)
    (hr : (w n).1 = (v n).1) : allowed g n w ↔ allowed g n v := by
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  apply hp
  apply Prod.ext
  · exact funext (fun j => he j.val (j.isLt.trans_le hi))
  rcases hi.eq_or_lt with h|h
  · subst i
    exact hr
  exact congrArg Prod.fst (he i h)

omit [MeasurableSpace R] [MeasurableSpace Y] in
private theorem mask_congr {g : Gate R Y}
    (hp : ∀ n w w', context n w = context n w' → (g n w ↔ g n w'))
    {n : ℕ} (w v : Path R Y) (he : ∀ i, i < n → w i = v i) :
    ∀ i, i < n → mask g w i = mask g v i := by
  intro i hi
  have ha := admit_congr hp (n := i) w v (fun j hj => he j (hj.trans hi))
    (congrArg Prod.fst (he i hi))
  by_cases hw : allowed g i w
  · simp only [mask,if_pos hw,if_pos (ha.mp hw),he i hi]
  · simp only [mask,if_neg hw,if_neg (mt ha.mpr hw)]

omit [MeasurableSpace R] [MeasurableSpace Y] in
private theorem mask_update {g : Gate R Y}
    (hp : ∀ n w w', context n w = context n w' → (g n w ↔ g n w'))
    (w : Path R Y) (n : ℕ) (z : R × Y) :
    ∀ i, i < n → mask g (Function.update w n z) i = mask g w i :=
  mask_congr hp _ _ (fun _i hi => Function.update_of_ne hi.ne _ _)

omit [MeasurableSpace R] [MeasurableSpace Y] in
private theorem masked_previous {g : Gate R Y}
    {n : ℕ} {w v : Path R Y} (he : ∀ i, i < n → mask g w i = mask g v i)
    (ha : allowed g n w) :
    (∀ i, i < n → w i = v i) := by
  intro i hi
  have hx : allowed g i w := fun j hj => ha j (hj.trans hi.le)
  have hh := he i hi
  by_cases hv : allowed g i v <;> simp [mask,hx,hv] at hh
  exact hh

private theorem roundAvg_dep (P : Process X R Y) (A : RequestStrategy R Y) (x : X)
    {g : Gate R Y} (hp : ∀ n w w', context n w = context n w' → (g n w ↔ g n w'))
    (n : ℕ) {F : Path R Y → ℝ≥0∞}
    (hdep : ∀ w w', (∀ i, i < n+1 → mask g w i = mask g w' i) → F w = F w') :
    ∀ w w', (∀ i, i < n → mask g w i = mask g w' i) →
      roundAvg P A x n F w = roundAvg P A x n F w' := by
  intro w v he
  have hpre (z z' : R × Y) :
      ∀ i, i < n → mask g (Function.update w n z) i = mask g (Function.update v n z') i :=
    fun i hi => (mask_update hp w n z i hi).trans
      ((he i hi).trans (mask_update hp v n z' i hi).symm)
  by_cases hh : ∀ i, i < n → w i = v i
  · have hhist : (fun i : Fin n => w i.val) = fun i : Fin n => v i.val :=
      funext fun i => hh _ i.isLt
    unfold roundAvg
    rw [hhist]
    apply lintegral_congr
    intro z
    apply hdep
    apply mask_congr hp
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
    · simp
    · simp [Function.update_of_ne hl.ne,hh i hl]
  · have hsame (z z' : R × Y) : F (Function.update w n z) = F (Function.update v n z') := by
      have hw := hpre z z'
      apply hdep
      intro i hi
      by_cases hl : i < n
      · exact hw _ hl
      have : i = n := by omega
      subst i
      have hdiff : ¬ ∀ j, j < n → Function.update w n z j = Function.update v n z' j := by
        intro h
        exact hh fun j hj => by simpa [Function.update_of_ne hj.ne] using h j hj
      have hn : ¬ allowed g n (Function.update w n z) :=
        fun h => hdiff (masked_previous hw h)
      have hn' : ¬ allowed g n (Function.update v n z') :=
        fun h => hdiff (fun j hj => (masked_previous (fun i hi => (hw i hi).symm) h j hj).symm)
      simp [mask,hn,hn']
    have hw (z : R × Y) : F (Function.update w n z) = F (Function.update v n (w n)) :=
      hsame _ _
    have hv (z : R × Y) : F (Function.update v n z) = F (Function.update v n (w n)) :=
      (hsame (w n) z).symm.trans (hsame _ _)
    unfold roundAvg
    simp_rw [hw,hv]
    simp

open Classical in
private def spent (d : Rate R Y) (g : Gate R Y) (n : ℕ) (w : Path R Y) : ℝ :=
  ∑ i ∈ Finset.range n, if allowed g i w then d.val i (context i w) else 0

private theorem spent_le {d : Rate R Y} {g : Gate R Y} {δ : ℝ} (hd : 0 ≤ δ)
    (hq : ∀ n w, allowed g n w → quote d n w ≤ δ) (n : ℕ) (w : Path R Y) :
    spent d g n w ≤ δ := by
  induction n with
  | zero => simpa [spent] using hd
  | succ n ih =>
    by_cases ha : allowed g n w
    · apply le_trans _ (hq n w ha)
      unfold spent quote
      apply Finset.sum_le_sum
      intro i hi
      split
      · exact le_rfl
      · exact d.pos _ _
    · simpa [spent,Finset.sum_range_succ,ha] using ih

omit [MeasurableSpace R] [MeasurableSpace Y] in
private theorem context_update (w : Path R Y) (n : ℕ) (z : R × Y) :
    context n (Function.update w n z) = ((fun i => w i.val),z.1) := by
  apply Prod.ext
  · exact funext fun i => Function.update_of_ne i.isLt.ne _ _
  · simp [context]


private theorem context_meas (n : ℕ) : Measurable (context (R := R) (Y := Y) n) :=
  (measurable_pi_lambda _ (fun j => measurable_pi_apply j.val)).prodMk (measurable_pi_apply n).fst

private theorem allowed_meas {g : Gate R Y} (hm : ∀ n, MeasurableSet {w | g n w}) (n : ℕ) :
    MeasurableSet {w | allowed g n w} := by
  simp only [allowed, Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => hm j

private theorem visible_meas {g : Gate R Y} (hm : ∀ n, MeasurableSet {w | g n w}) :
    Measurable (mask g) := by
  apply measurable_pi_lambda
  intro n
  exact Measurable.ite (allowed_meas hm n) (measurable_inl.comp (measurable_pi_apply n)) measurable_const

omit [MeasurableSpace R] [MeasurableSpace Y] in
private theorem context_same {w v : Path R Y} {n : ℕ} (he : ∀ i, i ≤ n → w i = v i) :
    context n w = context n v :=
  Prod.ext (funext fun i => he i.val i.isLt.le) (congrArg Prod.fst (he n le_rfl))

variable (f : (n : ℕ) → Hist R Y n × R → Y → ℝ≥0∞)
  (mf : ∀ n, Measurable (Function.uncurry (f n)))

open Classical in
private def ticket (g : Gate R Y) (n : ℕ) (w : Path R Y) : ℝ≥0∞ :=
  ∏ i ∈ Finset.range n, if allowed g i w then f i (context i w) (w i).2 else 1

include mf in
private theorem ticket_meas {g : Gate R Y} (n : ℕ)
    (hm : ∀ n, MeasurableSet {w | g n w}) : Measurable (ticket f g n) := by
  apply Finset.measurable_fun_prod
  intro i _
  exact Measurable.ite (allowed_meas hm i)
    ((mf i).comp ((context_meas i).prodMk (measurable_pi_apply i).snd)) measurable_const

omit [MeasurableSpace R] [MeasurableSpace Y] in
private theorem ticket_dep {g : Gate R Y}
    (hp : ∀ n w w', context n w = context n w' → (g n w ↔ g n w'))
    (n : ℕ) {w v : Path R Y} (he : ∀ i, i < n → w i = v i) :
    ticket f g n w = ticket f g n v := by
  apply Finset.prod_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  have hc := context_same (w := w) (v := v) (n := i) (fun j hj => he j (hj.trans_lt h))
  have ha := admit_congr hp (n := i) w v (fun j hj => he j (hj.trans h))
    (congrArg Prod.fst (he i h))
  by_cases hw : allowed g i w
  · simp only [if_pos hw,if_pos (ha.mp hw),hc,he i h]
  · simp only [if_neg hw,if_neg (mt ha.mpr hw)]

include mf in
private theorem pay_round (P H : Process X R Y) (A : RequestStrategy R Y) (x y : X)
    {g : Gate R Y} (hp : ∀ n w w', context n w = context n w' → (g n w ↔ g n w'))
    (n : ℕ) (hs : ∀ w, allowed g n w →
      let h := context n w
      ((H.rule n h).law x).withDensity (f n h) ≤ (P.rule n h).law y)
    {F : Path R Y → ℝ≥0∞} (hF : Measurable F)
    (hdep : ∀ w w', (∀ i, i < n+1 → mask g w i = mask g w' i) → F w = F w')
    (hm : ∀ n, MeasurableSet {w | g n w}) (w : Path R Y) :
    roundAvg H A x n (fun v => ticket f g (n+1) v * F v) w ≤
      ticket f g n w * roundAvg P A y n F w := by
  have := A.isMarkov n
  unfold roundAvg roundKernel
  have mP : Measurable (fun r => ∫⁻ z, F (Function.update w n (r,z))
      ∂mechKernel P y n ((fun i => w i.val),r)) :=
    (Measurable.lintegral_kernel_prod_right' (κ := (mechKernel P y n).comap
      (fun r => ((fun i => w i.val),r)) (measurable_const.prodMk measurable_id))
      (f := fun z => F (Function.update w n z)) (hF.comp (measurable_update w)))
  rw [Kernel.lintegral_compProd _ _ _
      (f := fun z => ticket f g (n+1) (Function.update w n z) * F (Function.update w n z))
      (((ticket_meas f mf (n+1) hm).mul hF).comp (measurable_update w)),
    Kernel.lintegral_compProd _ _ _ (f := fun z => F (Function.update w n z)) (hF.comp (measurable_update w)),
    ← lintegral_const_mul _ mP]
  apply lintegral_mono
  intro r
  let h : Hist R Y n × R := ((fun i => w i.val),r)
  let u := fun z : Y => Function.update w n (r,z)
  have hu (z : Y) : context n (u z) = h := context_update w _ _
  have had (z : Y) : allowed g n (u z) ↔ allowed g n (u (w n).2) :=
    admit_congr hp _ _ (fun i hi => by simp [u,Function.update_of_ne hi.ne]) (by simp [u])
  have hcost (z : Y) : ticket f g n (u z) = ticket f g n w :=
    ticket_dep f hp n (fun _i hi => Function.update_of_ne hi.ne _ _)
  change (∫⁻ z, ticket f g (n+1) (u z) * F (u z) ∂(H.rule n h).law x) ≤
    ticket f g n w * ∫⁻ z, F (u z) ∂(P.rule n h).law y
  by_cases ha : allowed g n (u (w n).2)
  · have hdw := hs _ ha
    rw [hu] at hdw
    have hwt (z : Y) : ticket f g (n+1) (u z) = ticket f g n w * f n h z := by
      rw [← hcost z]
      simp only [ticket,Finset.prod_range_succ,if_pos ((had z).mpr ha),hu,
        show (u z n).2 = z by simp [u]]
    have mF : Measurable (fun z => F (u z)) :=
      hF.comp ((measurable_update w).comp (measurable_const.prodMk measurable_id))
    have mt : Measurable (f n h) := (mf n).comp (measurable_const.prodMk measurable_id)
    simp_rw [hwt,mul_assoc]
    rw [lintegral_const_mul (ticket f g n w) (f := fun z => f n h z * F (u z)) (mt.mul mF)]
    apply mul_le_mul_right
    exact (lintegral_withDensity_eq_lintegral_mul _ mt mF).symm.trans_le (lintegral_mono' hdw le_rfl)
  · have hr (z : Y) : ¬ allowed g n (u z) := mt (had z).mp ha
    have hwt (z : Y) : ticket f g (n+1) (u z) = ticket f g n w := by
      rw [← hcost z]
      simp only [ticket,Finset.prod_range_succ,if_neg (hr z),mul_one]
    have he (z : Y) : F (u z) = F (u (w n).2) := by
      apply hdep
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h|h
      · subst i
        simp [mask,hr]
      exact (mask_update hp w n (r,z) i h).trans (mask_update hp w n (r,(w n).2) i h).symm
    have := (H.rule n h).isProb x
    have := (P.rule n h).isProb y
    simp_rw [hwt]
    have he' : (fun z => F (u z)) = fun _ => F (u (w n).2) := funext he
    simp only [show (fun z => ticket f g n w * F (u z)) =
        (fun _ => ticket f g n w * F (u (w n).2)) by exact funext fun z => congrArg _ (he z),
      he',lintegral_const,measure_univ,mul_one,le_refl]

include mf in
private theorem pay_integral (P H : Process X R Y) (A : RequestStrategy R Y) (x y : X)
    (g : Gate R Y) (hm : ∀ n, MeasurableSet {w | g n w})
    (hp : ∀ n w w', context n w = context n w' → (g n w ↔ g n w'))
    (m : ℕ) (hs : ∀ n < m, ∀ w, allowed g n w →
      let h := context n w
      ((H.rule n h).law x).withDensity (f n h) ≤ (P.rule n h).law y)
    (F : Path R Y → ℝ≥0∞) (hF : Measurable F)
    (hdep : ∀ w w', (∀ i, i < m → mask g w i = mask g w' i) → F w = F w') :
    (∫⁻ w, ticket f g m w * F w ∂interLaw H A x) ≤
      ∫⁻ w, F w ∂interLaw P A y := by
  induction m generalizing F with
  | zero =>
    have : IsProbabilityMeasure (interLaw H A x) := by unfold interLaw; infer_instance
    obtain ⟨u⟩ := nonempty_of_isProbabilityMeasure (interLaw H A x)
    have he : F = fun _ => F u :=
      funext fun w => hdep w u (by intro i hi; omega)
    have : IsProbabilityMeasure (interLaw P A y) := by unfold interLaw; infer_instance
    rw [he]
    simp [ticket]
  | succ n ih =>
    have hf' : ∀ w w', (∀ i, i ≤ n → w i = w' i) → F w = F w' := by
      intro w w' h
      exact hdep _ _ (mask_congr hp _ _ (fun i hi => h i (Nat.le_of_lt_succ hi)))
    have hw' : ∀ w w', (∀ i, i ≤ n → w i = w' i) →
        ticket f g (n+1) w * F w = ticket f g (n+1) w' * F w' := by
      intro w w' h
      rw [ticket_dep f hp (n+1) (w := w) (v := w') (fun i hi => h i (Nat.le_of_lt_succ hi)),hf' _ _ h]
    rw [round_disintegrate H A x n (F := fun v => ticket f g (n+1) v * F v)
      ((ticket_meas f mf _ hm).mul hF) hw', round_disintegrate P A y n hF hf']
    exact (lintegral_mono (pay_round f mf P H A x y hp n (hs n (Nat.lt_succ_self n)) hF hdep hm)).trans
      (ih (fun i hi => hs i (by omega)) _ (roundAvg_meas P A y n hF) (roundAvg_dep P A y hp n hdep))


private abbrev View (R Y : Type) (m : ℕ) := Fin m → (R × Y) ⊕ Unit

private def observe (g : Gate R Y) (m : ℕ) (w : Path R Y) : View R Y m :=
  fun i => mask g w i.val

private theorem obs_meas {g : Gate R Y} (hm : ∀ n, MeasurableSet {w | g n w}) (m : ℕ) :
    Measurable (observe g m) :=
  measurable_pi_lambda _ fun i => (measurable_pi_apply i.val).comp (visible_meas hm)

private def seen (P : Process X R Y) (A : RequestStrategy R Y) (x : X)
    (g : Gate R Y) (m : ℕ) : Measure (View R Y m) := (interLaw P A x).map (observe g m)

private theorem seen_prob (P : Process X R Y) (A : RequestStrategy R Y) (x : X)
    {g : Gate R Y} (hm : ∀ n, MeasurableSet {w | g n w}) (m : ℕ) :
    IsProbabilityMeasure (seen P A x g m) := by
  have : IsProbabilityMeasure (interLaw P A x) := by unfold interLaw; infer_instance
  exact Measure.isProbabilityMeasure_map (obs_meas hm m).aemeasurable

include mf in
private theorem ticket_decode
    (g : Gate R Y) (m : ℕ) (dflt : R × Y) :
    ∃ W : View R Y m → ℝ≥0∞, Measurable W ∧ ∀ w, W (observe g m w) = ticket f g m w := by
  classical
  let decode := Sum.elim (id : R × Y → R × Y) (fun _ : Unit => dflt)
  have md : Measurable decode := measurable_id.sumElim measurable_const
  let read := fun (u : View R Y m) (n : ℕ) =>
    if h : n < m then decode (u ⟨n,h⟩) else dflt
  have mr : Measurable read := by
    apply measurable_pi_lambda
    intro n
    by_cases hn : n < m
    · simp only [read,dif_pos hn]
      exact md.comp (measurable_pi_apply _)
    · simp [read,hn]
  let q := fun (n : ℕ) (u : View R Y m) =>
    if h : n < m then
      if u ⟨n,h⟩ = Sum.inr () then (1 : ℝ≥0∞)
      else f n (context n (read u)) (read u n).2
    else 1
  refine ⟨fun u => ∏ n ∈ Finset.range m, q n u,?_,?_⟩
  · apply Finset.measurable_fun_prod
    intro n hn
    have h := Finset.mem_range.mp hn
    simp only [q,dif_pos h]
    have hx : MeasurableSet ({Sum.inr ()} : Set ((R × Y) ⊕ Unit)) := by
      rw [measurableSet_sum_iff]
      constructor
      · convert MeasurableSet.empty using 1
        ext x
        simp
      · convert MeasurableSet.univ using 1
        ext x
        simp
    have mh : Measurable (fun u : View R Y m => u ⟨n,h⟩) := measurable_pi_apply _
    exact Measurable.ite (mh hx)
      measurable_const ((mf n).comp (((context_meas n).comp mr).prodMk
        ((measurable_pi_apply n).comp mr).snd))
  intro w
  apply Finset.prod_congr rfl
  intro n hn
  have h := Finset.mem_range.mp hn
  by_cases ha : allowed g n w
  · have he : ∀ i, i ≤ n → read (observe g m w) i = w i := by
      intro i hi
      have hx : allowed g i w := fun j hj => ha j (hj.trans hi)
      simp [read,observe,mask,hi.trans_lt h,hx,decode]
    have hu : observe g m w ⟨n,h⟩ ≠ Sum.inr () := by simp [observe,mask,ha]
    simp only [q,dif_pos h,if_neg hu,context_same he,he n le_rfl,if_pos ha]
  · have hu : observe g m w ⟨n,h⟩ = Sum.inr () := by simp [observe,mask,ha]
    simp only [q,dif_pos h,if_pos hu,if_neg ha]

include mf in
private theorem ticket_seen (P H : Process X R Y) (A : RequestStrategy R Y) (x y : X)
    (g : Gate R Y) (hm : ∀ n, MeasurableSet {w | g n w})
    (hp : ∀ n w w', context n w = context n w' → (g n w ↔ g n w'))
    (m : ℕ) (hs : ∀ n < m, ∀ w, allowed g n w →
      let h := context n w
      ((H.rule n h).law x).withDensity (f n h) ≤ (P.rule n h).law y)
    (W : View R Y m → ℝ≥0∞) (hW : Measurable W) (hw : ∀ w, W (observe g m w) = ticket f g m w) :
    (seen H A x g m).withDensity W ≤ seen P A y g m := by
  apply Measure.le_iff.mpr
  intro S hS
  let T := S.indicator (fun _ => (1 : ℝ≥0∞))
  have ht : Measurable T := measurable_const.indicator hS
  let F := T ∘ observe g m
  have hF : Measurable F := ht.comp (obs_meas hm m)
  have hv : ∀ w v, (∀ i, i < m → mask g w i = mask g v i) → F w = F v :=
    fun w v he => congrArg T (funext fun i => he i.val i.isLt)
  have h := pay_integral f mf P H A x y g hm hp m hs F hF hv
  have hz (μ : Measure (View R Y m)) : μ S = ∫⁻ u, T u ∂μ := by simp [T,lintegral_indicator hS]
  rw [hz,hz,lintegral_withDensity_eq_lintegral_mul _ hW ht,seen,seen,
    lintegral_map (hW.mul ht) (obs_meas hm m),lintegral_map ht (obs_meas hm m)]
  simp only [Pi.mul_apply,hw]
  exact h


private def postFailure (c : Charge R Y) (g : Gate R Y) (n : ℕ) : Set (Path R Y) :=
  {w | allowed g n w ∧ f n (context n w) (w n).2 <
      ENNReal.ofReal (Real.exp (-c.val n (context n w) (w n).2))}

open Classical in
private def debit (b : Rate R Y) (g : Gate R Y) (n : ℕ) (w : Path R Y) : ℝ≥0∞ :=
  ENNReal.ofReal (if allowed g n w then b.val n (context n w) else 0)

private theorem debit_m (b : Rate R Y) {g : Gate R Y} (hm : ∀ n, MeasurableSet {w | g n w})
    (n : ℕ) : Measurable (debit b g n) :=
  (Measurable.ite (allowed_meas hm n) ((b.meas n).comp (context_meas n))
    measurable_const).ennreal_ofReal

include mf in
private theorem fail_once (P : Process X R Y) (A : RequestStrategy R Y) (x : X)
    (g : Gate R Y) (hm : ∀ n, MeasurableSet {w | g n w})
    (hp : ∀ n w w', context n w = context n w' → (g n w ↔ g n w'))
    (c : Charge R Y) (b : Rate R Y) (n : ℕ)
    (hs : ∀ w, allowed g n w →
      let h := context n w
      (P.rule n h).law x {z | f n h z < ENNReal.ofReal (Real.exp (-c.val n h z))} ≤
        ENNReal.ofReal (b.val n h)) :
    interLaw P A x (postFailure f c g n) ≤ ∫⁻ w, debit b g n w ∂interLaw P A x := by
  let S := postFailure f c g n
  have m := (context_meas (R := R) (Y := Y) n).prodMk (measurable_pi_apply n).snd
  have hS : MeasurableSet S := (allowed_meas hm n).inter
    (measurableSet_lt ((mf n).comp m) (((c.meas n).comp m).neg.exp.ennreal_ofReal))
  let F := S.indicator (fun _ => (1 : ℝ≥0∞))
  have hF : Measurable F := measurable_const.indicator hS
  have hq := debit_m b hm n
  have hcon (w v : Path R Y) (he : ∀ i, i ≤ n → w i = v i) :
      F w = F v ∧ debit b g n w = debit b g n v := by
    have ha := admit_congr hp (n := n) w v (fun i hi => he i hi.le)
      (congrArg Prod.fst (he n le_rfl))
    have hc := context_same he
    have ht : w ∈ S ↔ v ∈ S := by simp only [S,postFailure,Set.mem_ofPred_eq,ha,hc,he n le_rfl]
    constructor
    · by_cases hw : w ∈ S
      · simp only [F,Set.indicator_of_mem hw,Set.indicator_of_mem (ht.mp hw)]
      · simp only [F,Set.indicator_of_notMem hw,Set.indicator_of_notMem (mt ht.mpr hw)]
    · by_cases hw : allowed g n w
      · simp only [debit,if_pos hw,if_pos (ha.mp hw),hc]
      · simp only [debit,if_neg hw,if_neg (mt ha.mpr hw)]
  rw [show interLaw P A x (postFailure f c g n) = ∫⁻ w, F w ∂interLaw P A x by
      simp [F,lintegral_indicator hS,S],round_disintegrate P A x n hF (fun w v he => (hcon w v he).1),
      round_disintegrate P A x n hq (fun w v he => (hcon w v he).2)]
  apply lintegral_mono
  intro w
  have := A.isMarkov n
  unfold roundAvg roundKernel
  rw [Kernel.lintegral_compProd _ _ _ (f := fun z => F (Function.update w n z))
      (hF.comp (measurable_update w)),
    Kernel.lintegral_compProd _ _ _ (f := fun z => debit b g n (Function.update w n z))
      (hq.comp (measurable_update w))]
  apply lintegral_mono
  intro r
  let h : Hist R Y n × R := ((fun i => w i.val),r)
  let u := fun z : Y => Function.update w n (r,z)
  have hu (z : Y) : context n (u z) = h := context_update w _ _
  have hz (z : Y) : (u z n).2 = z := by simp [u]
  have had (z : Y) : allowed g n (u z) ↔ allowed g n (u (w n).2) :=
    admit_congr hp _ _ (fun i hi => by simp [u,Function.update_of_ne hi.ne]) (by simp [u])
  change (∫⁻ z, F (u z) ∂(P.rule n h).law x) ≤ ∫⁻ z, debit b g n (u z) ∂(P.rule n h).law x
  have := (P.rule n h).isProb x
  by_cases ha : allowed g n (u (w n).2)
  · let T := {z | f n h z < ENNReal.ofReal (Real.exp (-c.val n h z))}
    have hf : Measurable (f n h) := (mf n).comp (measurable_const.prodMk measurable_id)
    have hc : Measurable (c.val n h) := (c.meas n).comp (measurable_const.prodMk measurable_id)
    have hT : MeasurableSet T := measurableSet_lt hf hc.neg.exp.ennreal_ofReal
    have h1 : (fun z => F (u z)) = T.indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext z
      have hmem : u z ∈ S ↔ z ∈ T := by
        simp only [S,T,postFailure,Set.mem_ofPred_eq,(had z).mpr ha,hu,hz,true_and]
      by_cases hz' : u z ∈ S
      · simp only [F,Set.indicator_of_mem hz',Set.indicator_of_mem (hmem.mp hz')]
      · simp only [F,Set.indicator_of_notMem hz',Set.indicator_of_notMem (mt hmem.mpr hz')]
    have h2 (z : Y) : debit b g n (u z) = ENNReal.ofReal (b.val n h) := by
      simp only [debit,if_pos ((had z).mpr ha),hu]
    have hh := hs _ ha
    rw [hu] at hh
    rw [h1,lintegral_indicator hT]
    simp_rw [h2]
    simpa only [lintegral_const,measure_univ,one_mul,mul_one,Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter] using hh
  · have h0 (z : Y) : F (u z) = 0 :=
      Set.indicator_of_notMem (fun h => ha ((had z).mp h.1)) _
    simp_rw [h0]
    simp


private theorem cost_ok (g : Gate R Y) (c : Charge R Y) (E : ℝ)
    (hE : 0 < E) (m : ℕ)
    (hs : ∀ n < m, ∀ w, allowed g n w →
      ∀ y, paid c n w + c.val n (context n w) y ≤ E) (w : Path R Y)
    (hw : ∀ n < m, w ∉ postFailure f c g n) :
    ENNReal.ofReal (Real.exp (-E)) ≤ ticket f g m w := by
  classical
  let a := fun n => if allowed g n w then c.val n (context n w) (w n).2 else 0
  have hb : (∑ n ∈ Finset.range m, a n) ≤ E := by
    clear hw
    induction m with
    | zero => simpa using hE.le
    | succ n ih =>
      rw [Finset.sum_range_succ]
      by_cases ha : allowed g n w
      · refine le_trans ?_ (hs n (Nat.lt_succ_self n) w ha (w n).2)
        apply add_le_add
        · unfold paid
          apply Finset.sum_le_sum
          intro i _
          unfold a
          split
          · exact le_rfl
          · exact c.pos _ _ _
        · simp [a,ha]
      · simpa [a,ha] using ih (fun i hi => hs i (by omega))
  refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hb))).trans ?_
  rw [← Finset.sum_neg_distrib,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  apply Finset.prod_le_prod'
  intro i hi
  by_cases ha : allowed g i w
  · simp only [a,if_pos ha]
    exact le_of_not_gt fun ht => hw i (Finset.mem_range.mp hi) ⟨ha,ht⟩
  · simp [a,ha]

include mf in
private theorem fail_total (P : Process X R Y) (A : RequestStrategy R Y) (x : X)
    (g : Gate R Y) (hm : ∀ n, MeasurableSet {w | g n w})
    (hp : ∀ n w w', context n w = context n w' → (g n w ↔ g n w'))
    (c : Charge R Y) (b : Rate R Y) (E D : ℝ) (he : 0 < E) (hd : 0 ≤ D)
    (hq : ∀ n w, allowed g n w → quote b n w ≤ D)
    (m : ℕ) (hc : ∀ n < m, ∀ w, allowed g n w →
      ∀ y, paid c n w + c.val n (context n w) y ≤ E)
    (hs : ∀ n < m, ∀ w, allowed g n w →
      let h := context n w
      (P.rule n h).law x {z | f n h z < ENNReal.ofReal (Real.exp (-c.val n h z))} ≤
        ENNReal.ofReal (b.val n h)) :
    interLaw P A x {w | ticket f g m w < ENNReal.ofReal (Real.exp (-E))} ≤ ENNReal.ofReal D := by
  have : IsProbabilityMeasure (interLaw P A x) := by unfold interLaw; infer_instance
  refine le_trans (measure_mono ?_) ((measure_biUnion_finset_le (Finset.range m)
    (postFailure f c g)).trans ?_)
  · intro w hw
    by_contra h
    apply not_lt.mpr (cost_ok f g c E he m hc w ?_) hw
    intro n hn hn'
    exact h (Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hn,hn'⟩⟩)
  refine le_trans (Finset.sum_le_sum (fun i hi =>
    fail_once f mf P A x g hm hp c b i (hs i (Finset.mem_range.mp hi)))) ?_
  rw [← lintegral_finsetSum _ (fun i _ => debit_m b hm i)]
  refine le_trans ?_ (show (∫⁻ _w, ENNReal.ofReal D ∂interLaw P A x) ≤ ENNReal.ofReal D by simp)
  apply lintegral_mono
  intro w
  have hx := ENNReal.ofReal_le_ofReal (spent_le hd hq m w)
  unfold spent at hx
  rw [ENNReal.ofReal_sum_of_nonneg] at hx
  · exact hx
  intro i _
  split
  · exact b.pos _ _
  · exact le_rfl

private theorem quote_meas (d : Rate R Y) (n : ℕ) : Measurable (quote d n) :=
  Finset.measurable_fun_sum _ fun i _ => (d.meas i).comp (context_meas i)

private theorem paid_meas (c : Charge R Y) (n : ℕ) : Measurable (paid c n) :=
  Finset.measurable_fun_sum _ fun i _ => (c.meas i).comp
    ((context_meas i).prodMk (measurable_pi_apply i).snd)

private theorem seen_eq (P : Process X R Y) (A : RequestStrategy R Y) (x : X)
    {g : Gate R Y} (hm : ∀ n, MeasurableSet {w | g n w}) (m : ℕ) :
    (output P A g x).map (fun u (i : Fin m) => u i.val) = seen P A x g m := by
  unfold output
  rw [Measure.map_map (measurable_pi_lambda _ (fun _ => measurable_pi_apply _)) (visible_meas hm)]
  rfl

include mf in
private theorem transfer (U V P : Process X R Y) (A : RequestStrategy R Y) (x y : X)
    (g : Gate R Y) (hm : ∀ n, MeasurableSet {w | g n w})
    (hp : ∀ n w w', context n w = context n w' → (g n w ↔ g n w'))
    (c : Charge R Y) (b : Rate R Y) (E D : ℝ) (he : 0 < E) (hd : 0 ≤ D)
    (hq : ∀ n w, allowed g n w → quote b n w ≤ D)
    (m : ℕ) (hs : ∀ n < m, ∀ w, allowed g n w →
      let h := context n w
      ((V.rule n h).law x).withDensity (f n h) ≤ (P.rule n h).law y ∧
      (U.rule n h).law x {z | f n h z < ENNReal.ofReal (Real.exp (-c.val n h z))} ≤
        ENNReal.ofReal (b.val n h) ∧ (∀ z, paid c n w + c.val n h z ≤ E)) :
    ∃ W : View R Y m → ℝ≥0∞, Measurable W ∧
      (seen V A x g m).withDensity W ≤ seen P A y g m ∧
      seen U A x g m {u | W u < ENNReal.ofReal (Real.exp (-E))} ≤ ENNReal.ofReal D := by
  have : IsProbabilityMeasure (interLaw U A x) := by unfold interLaw; infer_instance
  obtain ⟨d⟩ := nonempty_of_isProbabilityMeasure (interLaw U A x)
  obtain ⟨W,hW,hw⟩ := ticket_decode f mf g m (d 0)
  refine ⟨W,hW,ticket_seen f mf P V A x y g hm hp m (fun n hn w ha =>
    (hs n hn w ha).1) W hW hw,?_⟩
  rw [seen,Measure.map_apply (obs_meas hm m) (measurableSet_lt hW measurable_const)]
  simp only [Set.preimage_ofPred_eq,hw]
  exact fail_total f mf U A x g hm hp c b E D he hd hq m (fun n hn w ha =>
    (hs n hn w ha).2.2) (fun n hn w ha => (hs n hn w ha).2.1)

end

private theorem history {R Y : Type} [MeasurableSpace R] [MeasurableSpace Y]
    (c : Charge R Y) (d : Rate R Y) (n : ℕ) (w v : Path R Y)
    (h : context n w = context n v) :
    paid c n w = paid c n v ∧ quote d n w = quote d n v := by
  have he (i : ℕ) (hi : i < n) : w i = v i :=
    congrFun (congrArg Prod.fst h) ⟨i,hi⟩
  have hc (i : ℕ) (hi : i ≤ n) : context i w = context i v := by
    rcases hi.eq_or_lt with rfl | hlt
    · exact h
    · apply Prod.ext
      · funext j
        exact he _ (j.isLt.trans hlt)
      · exact congrArg Prod.fst (he i hlt)
  constructor
  · apply Finset.sum_congr rfl
    intro i hi
    have hl := Finset.mem_range.mp hi
    rw [hc i hl.le, he i hl]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [hc i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]


private theorem certified_density {Y : Type} [MeasurableSpace Y] (P Q : Measure Y)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (W : Y → ℝ≥0∞) (hW : Measurable W)
    (h : P.withDensity W ≤ Q) : W ≤ᵐ[P] Q.rnDeriv P := by
  have : IsFiniteMeasure (P.withDensity W) := isFiniteMeasure_of_le _ h
  have hr := Measure.rnDeriv_add' (Q - P.withDensity W) (P.withDensity W) P
  rw [Measure.sub_add_cancel_of_le h] at hr
  filter_upwards [hr,Measure.rnDeriv_withDensity P hW] with p hp hpf
  rw [hp,Pi.add_apply,hpf]
  exact le_add_self

theorem solution {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y] (adj : X → X → Prop)
    (P : Process X R Y) (A : RequestStrategy R Y) (c : Charge R Y)
    (b : Rate R Y) (E D : ℝ) (he : 0 < E) (hd : 0 ≤ D) (m : ℕ) :
    let g : Gate R Y := fun n w => paid c n w < E ∧ quote b n w ≤ D
    (∀ n < m, ∀ w, allowed g n w →
      Certified adj ((P.rule n (context n w)).law) (c.val n (context n w)) (b.val n (context n w)) ∧
      ∀ y, paid c n w + c.val n (context n w) y ≤ E) →
    Certified adj
      (fun x => (output P A g x).map (fun w (i : Fin m) => w i.val))
      (fun _ => E) D := by
  intro g hs
  have hm (n : ℕ) : MeasurableSet {w | g n w} :=
    (measurableSet_lt (paid_meas c n) measurable_const).inter
      (measurableSet_le (quote_meas b n) measurable_const)
  have hp (n : ℕ) (w v : Path R Y) (h : context n w = context n v) : g n w ↔ g n v := by
    obtain ⟨h1,h2⟩ := history c b n w v h
    unfold g
    rw [h1,h2]
  have hq (n : ℕ) (w : Path R Y) (h : allowed g n w) : quote b n w ≤ D := (h n le_rfl).2
  simp_rw [seen_eq P A _ hm m]
  refine ⟨fun x => seen_prob P A x hm m,measurable_const,fun _ => he.le,hd,?_⟩
  intro x y hxy
  let f := fun n => (mechKernel P y n).rnDeriv (mechKernel P x n)
  have mf : ∀ n, Measurable (Function.uncurry (f n)) :=
    fun n => Kernel.measurable_rnDeriv _ _
  have hx := seen_prob P A x hm m
  have hy := seen_prob P A y hm m
  obtain ⟨W,hW,hw,ht⟩ := transfer f mf P P P A x y g hm hp c b E D he hd hq m
    (fun n hn w ha => by
      let h := context n w
      have heq : f n h =ᵐ[(P.rule n h).law x]
          ((P.rule n h).law y).rnDeriv ((P.rule n h).law x) :=
        Kernel.rnDeriv_eq_rnDeriv_measure (κ := mechKernel P y n) (η := mechKernel P x n)
          (a := h)
      have := (P.rule n h).isProb x
      have := (P.rule n h).isProb y
      obtain ⟨hcert,he'⟩ := hs n hn w ha
      refine ⟨?_,?_,he'⟩
      · rw [withDensity_congr_ae heq]
        exact Measure.withDensity_rnDeriv_le _ _
      · refine le_trans (measure_mono_ae ?_) (hcert.2.2.2.2 x y hxy)
        filter_upwards [heq] with z hz
        change f n h z < _ → _
        rw [hz]
        exact id)
  refine le_trans (measure_mono_ae ?_) ht
  filter_upwards [certified_density _ _ W hW hw] with u hu
  intro hu'
  exact lt_of_le_of_lt hu hu'
