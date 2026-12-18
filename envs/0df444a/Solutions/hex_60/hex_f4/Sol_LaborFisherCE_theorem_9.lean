-- Prove2me | solution 1 for LaborFisherCE.theorem_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:08:14.372045+00:00
-- url     : https://prove2.me/submissions/291072c5-c4d0-4e21-8fe8-339342572c0e

import Theorems.hex_f8.hex_a6.Thm_FanGlicksberg_kakutani_fan_glicksberg
import Definitions.hex_ef.hex_0c.Def_LaborFisherCE_Preferences
open LaborFisherCE Finset Filter Topology Set
private abbrev V (k : ℕ) := Fin k → ℝ

private lemma compact_fixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (hk : IsCompact K) (hne : K.Nonempty) (hc : Convex ℝ K)
    (R : E → E → Prop) (hR : IsClosed {q : E × E | R q.1 q.2})
    (hn : ∀ x ∈ K, ∃ y ∈ K, R x y) (hv : ∀ x ∈ K, Convex ℝ {y | y ∈ K ∧ R x y}) :
    ∃ x ∈ K, R x x := by
  classical
  let F (x : E) := {y | y ∈ K ∧ R x y}
  have hu : UpperHemicontinuousOn F K := by
    apply UpperHemicontinuousOn.of_forall_isOpen
    intro x hx U hU hsub
    let bad := ((K ×ˢ (K ∩ Uᶜ)) ∩ {q : E × E | R q.1 q.2})
    have hb : IsCompact bad := (hk.prod (hk.inter_right hU.isClosed_compl)).inter_right hR
    have hnot : x ∉ Prod.fst '' bad := by
      rintro ⟨⟨a,b⟩, ⟨⟨_,hb',hb''⟩,hr⟩,rfl⟩
      exact hb'' (hsub ⟨hb',hr⟩)
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((hb.image continuous_fst).isClosed.isOpen_compl.mem_nhds hnot),self_mem_nhdsWithin] with a hbad ha
    intro b ⟨hb',hr⟩
    by_contra hu'
    exact hbad ⟨(a,b),⟨⟨ha,hb',hu'⟩,hr⟩,rfl⟩
  obtain ⟨x,hx,h⟩ := FanGlicksberg.kakutani_fan_glicksberg K hne hk hc F hu
    (fun _ _ _ hh => hh.1) hn hv (fun x _ => hk.isClosed.inter
      (hR.preimage (continuous_const.prodMk continuous_id : Continuous (fun y : E => (x,y)))))
  exact ⟨x,hx,h.2⟩

private lemma equilibrium_game {I : Type} [Fintype I] {k : ℕ}
    (X : I → Set (V k)) (hC : ∀ i, IsCompact (X i)) (hV : ∀ i, Convex ℝ (X i))
    (hN : ∀ i, (X i).Nonempty)
    (g u : I → (I → V k) → V k → ℝ)
    (cg : ∀ i, Continuous (fun q : (I → V k) × V k => g i q.1 q.2))
    (cu : ∀ i, Continuous (fun q : (I → V k) × V k => u i q.1 q.2))
    (ag : ∀ i s z w (a b : ℝ), a+b=1 →
      g i s (a • z + b • w) = a*g i s z + b*g i s w)
    (qu : ∀ i s, ∀ z ∈ X i, ∀ w ∈ X i, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
      min (u i s z) (u i s w) ≤ u i s (a • z + b • w))
    (sl : ∀ s, (∀ i, s i ∈ X i) → ∀ i, ∃ z ∈ X i, 0 < g i s z) :
    ∃ s, ∀ i, s i ∈ X i ∧ 0 ≤ g i s (s i) ∧
      ∀ z ∈ X i, 0 ≤ g i s z → u i s z ≤ u i s (s i) := by
  classical
  let K := Set.univ.pi X
  let R (s t : I → V k) := ∀ i, 0 ≤ g i s (t i) ∧ ∀ z ∈ X i,
    g i s z ≤ 0 ∨ u i s z ≤ u i s (t i)
  have cont {F : I → (I → V k) → V k → ℝ}
      (c : ∀ i, Continuous (fun q : (I → V k) × V k => F i q.1 q.2)) (i : I)
      {A : Type} [TopologicalSpace A] {s : A → I → V k} {z : A → V k}
      (cs : Continuous s) (cz : Continuous z) : Continuous (fun a => F i (s a) (z a)) :=
    (c i).comp (cs.prodMk cz)
  have hR : IsClosed {q : (I → V k) × (I → V k) | R q.1 q.2} := by
    dsimp [R]
    simp_rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    apply IsClosed.inter (isClosed_le continuous_const (cont cg i continuous_fst ((continuous_apply i).comp continuous_snd)))
    change IsClosed {q : (I → V k) × (I → V k) | ∀ z ∈ X i, g i q.1 z ≤ 0 ∨ u i q.1 z ≤ u i q.1 (q.2 i)}
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun z => isClosed_iInter fun _ =>
      (isClosed_le (cont cg i continuous_fst continuous_const) continuous_const).union
        (isClosed_le (cont cu i continuous_fst continuous_const)
          (cont cu i continuous_fst ((continuous_apply i).comp continuous_snd)))
  have hn (s) (hs : s ∈ K) (i) : ∃ w ∈ X i, 0 ≤ g i s w ∧
      ∀ z ∈ X i, 0 ≤ g i s z → u i s z ≤ u i s w := by
    obtain ⟨z,hz,h⟩ := sl s (fun i => hs i trivial) i
    let A := X i ∩ {w | 0 ≤ g i s w}
    have hA : IsCompact A := (hC i).inter_right (isClosed_le continuous_const
      (cont cg i continuous_const continuous_id))
    obtain ⟨w,hw,hmax⟩ := hA.exists_isMaxOn ⟨z,hz,h.le⟩
      (cont cu i continuous_const continuous_id).continuousOn
    exact ⟨w,hw.1,hw.2,fun z h₁ h₂ => hmax ⟨h₁,h₂⟩⟩
  obtain ⟨s,hs,hr⟩ := compact_fixed K (isCompact_univ_pi hC)
    ⟨fun i => (hN i).choose, fun i _ => (hN i).choose_spec⟩
    (fun _ hx _ hy a b ha hb hab i _ => hV i (hx i trivial) (hy i trivial) ha hb hab) R hR
    (by
      intro s hs
      choose w hw hg hu using hn s hs
      exact ⟨w,fun i _ => hw i,fun i => ⟨hg i, fun z hz => or_iff_not_imp_left.mpr
        fun h => hu i z hz (le_of_lt (lt_of_not_ge h))⟩⟩)
    (by
      rintro s hs v ⟨hv,hv'⟩ w ⟨hw,hw'⟩ a b ha hb hab
      refine ⟨fun i _ => hV i (hv i trivial) (hw i trivial) ha hb hab,fun i => ⟨?_,?_⟩⟩
      · rw [show (a • v + b • w) i = a • v i + b • w i from rfl,ag _ _ _ _ _ _ hab]
        exact add_nonneg (mul_nonneg ha (hv' i).1) (mul_nonneg hb (hw' i).1)
      · intro z hz
        by_cases hg : g i s z ≤ 0
        · exact Or.inl hg
        · exact Or.inr ((le_min (((hv' i).2 z hz).resolve_left hg)
            (((hw' i).2 z hz).resolve_left hg)).trans
            (qu i s _ (hv i trivial) _ (hw i trivial) a b ha hb hab)))
  refine ⟨s,fun i => ⟨hs i trivial,(hr i).1,?_⟩⟩
  intro z hz hg
  obtain ⟨w,hw,hg'⟩ := sl s (fun i => hs i trivial) i
  let path (t : ℝ) := (1-t) • z + t • w
  have hp : Continuous path := by dsimp [path]; fun_prop
  have limit : Tendsto (fun t => u i s (path t)) (𝓝[>] (0:ℝ)) (𝓝 (u i s z)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa [path] using (cont cu i continuous_const hp).continuousAt (x := 0) |>.tendsto
  apply le_of_tendsto limit
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with t ht ht'
  have ht0 : 0<t := ht
  have hmem : path t ∈ X i := hV i hz hw (by linarith) ht0.le (by ring)
  apply ((hr i).2 _ hmem).resolve_left
  rw [show path t = _ from rfl,ag _ _ _ _ _ _ (by ring)]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht'.le) hg,mul_pos ht0 hg']

private def box {k} (A : ℝ) : Set (V k) := Icc 0 (fun _ => A)
private def cap {k} (z : V k) : V k := fun l => max (z l) 0

private lemma cap_eq {k} {z : V k} (hz : z ∈ orthant k) : cap z = z :=
  funext fun l => max_eq_left (hz l)

private lemma cap_cont {k} {u : V k → ℝ} (h : ContinuousOn u (orthant k)) :
    Continuous (fun z => u (cap z)) := by
  apply h.comp_continuous (f := cap)
  · unfold cap; fun_prop
  · intro z l; exact le_max_right _ _

private lemma value_mix {k} (p z w : V k) (a b : ℝ) :
    cost p (a • z + b • w) = a*cost p z + b*cost p w := by
  simp [cost,mul_sum, mul_add,sum_add_distrib,mul_left_comm]

private lemma cost_cont {A : Type*} [TopologicalSpace A] {k} {p z : A → V k}
    (h : Continuous p) (h' : Continuous z) : Continuous (fun t => cost (p t) (z t)) := by
  unfold cost
  fun_prop

private lemma mix_user {k} {u : V k → ℝ} (hs : IsStrictlyQuasiconcaveOn (orthant k) u)
    {x y : V k} (hx : x ∈ orthant k) (hy : y ∈ orthant k) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    min (u x) (u y) ≤ u (a • x + b • y) := by
  rcases ha.eq_or_lt with h|h
  · simp [← h,show b=1 by linarith]
  rcases hb.eq_or_lt with h'|h'
  · simp [← h',show a=1 by linarith]
  by_cases he : x=y
  · simp [he,← add_smul,hab]
  · simpa [show 1-a=b by linarith] using (hs _ hx _ hy he a h (by linarith)).le

private def excess {n m k} (x : Fin n → V k) (y : Fin m → V k) : V k :=
  fun l => (∑ i, x i l) - ∑ j, y j l

private lemma truncated {n m k} (M : Market n m k) (hm : M.Standing) (ha : M.Assumption2)
    (s D : ℝ) (hs : 0<s) (hD : 0<D) (hE : ∀ j, s*M.E j < 1) :
    ∃ (p : V k) (x : Fin n → V k) (y : Fin m → V k),
    p ∈ stdSimplex ℝ (Fin k) ∧
    (∀ q ∈ stdSimplex ℝ (Fin k), cost q (excess x y) ≤ cost p (excess x y)) ∧
    (∀ i, x i ∈ box D ∧ cost p (x i) ≤ s*M.B i ∧
      ∀ z ∈ box D, cost p z ≤ s*M.B i → M.u i z ≤ M.u i (x i)) ∧
    (∀ j, y j ∈ box 1 ∧ s*M.E j ≤ cost p (y j) ∧
      ∀ z ∈ box 1, s*M.E j ≤ cost p z → M.d j (y j) ≤ M.d j z) := by
  classical
  let I := Unit ⊕ Fin n ⊕ Fin m
  let a : I := .inl ()
  let b (i : Fin n) : I := .inr (.inl i)
  let e (j : Fin m) : I := .inr (.inr j)
  let X : I → Set (V k) := Sum.elim (fun _ => stdSimplex ℝ (Fin k))
    (Sum.elim (fun _ => box D) (fun _ => box 1))
  let g : I → (I → V k) → V k → ℝ := Sum.elim (fun _ _ _ => 1)
    (Sum.elim (fun i v z => s*M.B i - cost (v a) z) (fun j v z => cost (v a) z - s*M.E j))
  let u : I → (I → V k) → V k → ℝ := Sum.elim
    (fun _ v z => cost z (excess (fun i => v (b i)) (fun j => v (e j))))
    (Sum.elim (fun i _ z => M.u i (cap z)) (fun j _ z => -M.d j (cap z)))
  obtain ⟨v,hv⟩ := equilibrium_game X
    (by rintro (_ | (i|j)) <;> first | exact isCompact_stdSimplex _ _ | exact isCompact_Icc)
    (by rintro (_ | (i|j)) <;> first | exact convex_stdSimplex _ _ | exact convex_Icc _ _)
    (by
      rintro (_ | (i|j))
      · exact ⟨Pi.single (⟨0,hm.2.2.1⟩ : Fin k) 1,single_mem_stdSimplex _ _⟩
      · exact ⟨0,le_rfl,fun _ => hD.le⟩
      · exact ⟨0,le_rfl,fun _ => zero_le_one⟩) g u
    (by
      rintro (_ | (i|j)) <;> dsimp [g]
      · fun_prop
      · exact continuous_const.sub (cost_cont (by fun_prop) continuous_snd)
      · exact (cost_cont (by fun_prop) continuous_snd).sub continuous_const)
    (by
      rintro (_ | (i|j)) <;> dsimp [u]
      · apply cost_cont continuous_snd
        unfold excess
        fun_prop
      · exact (cap_cont (ha.1 i).1).comp continuous_snd
      · exact ((cap_cont (ha.2 j).1).comp continuous_snd).neg)
    (by
      rintro (_ | (i|j)) v z w A B H <;> dsimp [g] <;> try simp only [value_mix]
      · linarith
      · linear_combination -(s*M.B i) * H
      · linear_combination (s*M.E j) * H)
    (by
      rintro (_ | (i|j)) v z hz w hw A B hA hB h
      · change min (cost z _) (cost w _) ≤ cost (A • z + B • w) _
        let t := excess (fun i => v (b i)) (fun j => v (e j))
        have H (q : V k) : cost q t = cost t q := by simp [cost,mul_comm]
        rw [H,H,H,value_mix]
        nlinarith [mul_le_mul_of_nonneg_left (min_le_left (cost t z) (cost t w)) hA,
          mul_le_mul_of_nonneg_left (min_le_right (cost t z) (cost t w)) hB,
          congrArg (fun r : ℝ => r * min (cost t z) (cost t w)) h]
      · have hv' : A • z + B • w ∈ orthant k := fun l =>
          add_nonneg (mul_nonneg hA (hz.1 l)) (mul_nonneg hB (hw.1 l))
        simpa [u,cap_eq hz.1,cap_eq hw.1,cap_eq hv'] using mix_user (ha.1 i).2.2 hz.1 hw.1 hA hB h
      · have hv' : A • z + B • w ∈ orthant k := fun l =>
          add_nonneg (mul_nonneg hA (hz.1 l)) (mul_nonneg hB (hw.1 l))
        have H := (ha.2 j).2.2 z hz.1 w hw.1 A hA (by linarith)
        simpa [u,cap_eq hz.1,cap_eq hw.1,cap_eq hv',← neg_sup, show 1-A=B by linarith] using neg_le_neg H)
    (by
      intro v hv
      rintro (_ | (i|j))
      · exact ⟨v a,hv a,one_pos⟩
      · exact ⟨0,⟨le_rfl,fun _ => hD.le⟩,by simpa [g,cost] using mul_pos hs (hm.2.2.2.1 i)⟩
      · refine ⟨fun _ => 1,⟨fun _ => zero_le_one,le_rfl⟩,?_⟩
        have H : ∑ l, v a l = 1 := (hv a).2
        simpa [g,cost,H] using sub_pos.mpr (hE j))
  refine ⟨v a,fun i => v (b i),fun j => v (e j),(hv a).1,
    fun q hq => (hv a).2.2 q hq zero_le_one,?_,?_⟩
  · intro i
    have hh := hv (b i)
    exact ⟨hh.1,sub_nonneg.mp hh.2.1,fun z hz hc => by
      simpa [u,b,cap_eq hz.1,cap_eq hh.1.1] using hh.2.2 z hz (sub_nonneg.mpr hc)⟩
  · intro j
    have hh := hv (e j)
    exact ⟨hh.1,sub_nonneg.mp hh.2.1,fun z hz hc => by
      simpa [u,e,cap_eq hz.1,cap_eq hh.1.1] using hh.2.2 z hz (sub_nonneg.mpr hc)⟩

private def axis {k} (l : Fin k) : V k := fun t => if t=l then 1 else 0

private lemma small {n m k} (M : Market n m k) (ha : M.Assumption2) :
    ∃ δ : ℝ, 0<δ ∧ δ<1 ∧ ∀ j l, M.d j (fun _ => δ) < M.d j (axis l) := by
  have hlim : Tendsto (fun t : ℝ => (fun _ : Fin k => t)) (𝓝[>] 0) (𝓝[orthant k] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_pi_nhds.mpr (fun _ => tendsto_nhdsWithin_of_tendsto_nhds tendsto_id),
      eventually_nhdsWithin_of_forall fun _ ht _ => ht.le⟩
  have H (j : Fin m) (l : Fin k) : ∀ᶠ t in 𝓝[>] (0:ℝ), M.d j (fun _ => t) < M.d j (axis l) := by
    have hp : (0 : V k) ≤ axis l := by intro t; simp [axis]; split <;> norm_num
    have h := (ha.2 j).2.1 0 (fun _ => le_rfl) _ hp ⟨l,by simp [axis]⟩
    exact (((ha.2 j).1 0 (fun _ => le_rfl)).tendsto.comp hlim).eventually_lt tendsto_const_nhds h
  have h0 : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  exact (h0.and (((eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds).and
    (eventually_all.2 fun j => eventually_all.2 (H j)))).exists

private lemma uncap_user {k} {p x : V k} {u : V k → ℝ} {B D : ℝ}
    (hs : IsStrictlyQuasiconcaveOn (orthant k) u) (hx : x ∈ box D)
    (hint : ∀ l, x l < D) (hc : cost p x ≤ B)
    (opt : ∀ z ∈ box D, cost p z ≤ B → u z ≤ u x) : x ∈ demandSet u p B := by
  refine ⟨⟨hx.1,hc⟩,?_⟩
  intro z hz
  by_contra! hh
  have H (l) : ∀ᶠ t : ℝ in 𝓝[>] 0, (1-t)*x l + t*z l < D := by
    have c : Continuous (fun t : ℝ => (1-t)*x l + t*z l) := by fun_prop
    exact (c.continuousAt.eventually_lt continuousAt_const (by simpa using hint l : (1-(0:ℝ))*x l+0*z l < D)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,(ht : 0<t),ht',hb⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t from self_mem_nhdsWithin).and
    (((eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds).and
      (eventually_all.2 H))).exists
  let w := (1-t) • x + t • z
  have hbox : w ∈ box D := ⟨fun l => add_nonneg (mul_nonneg (by linarith) (hx.1 l))
    (mul_nonneg ht.le (hz.1 l)), fun l => (hb l).le⟩
  have hcost : cost p w ≤ B := by
    rw [show cost p w = _ from value_mix p x z (1-t) t]
    nlinarith [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ht'.le),
      mul_le_mul_of_nonneg_left hz.2 ht.le]
  have hs' := hs x hx.1 z hz.1 (fun h => hh.ne (congrArg u h)) (1-t) (by linarith) (by linarith)
  rw [min_eq_left hh.le,sub_sub_cancel] at hs'
  exact hs'.not_ge (opt _ hbox hcost)

private lemma excess_cost {n m k} (p : V k) (x : Fin n → V k) (y : Fin m → V k) :
    cost p (excess x y) = ∑ i, cost p (x i) - ∑ j, cost p (y j) := by
  simp only [cost,excess,mul_sub,sum_sub_distrib,mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin n))),sum_comm (s := (univ : Finset (Fin m)))]

private lemma user_bound {k : ℕ} {p z x : Fin k → ℝ} {B : ℝ} {u : (Fin k → ℝ) → ℝ}
    (hp : ∀ l, 0 ≤ p l) (hx : x ∈ demandSet u p B) (hz : z ∈ orthant k)
    (hu : LocallyNonSatiated u) (h : u x ≤ u z) : B ≤ cost p z := by
  by_contra! hc
  obtain ⟨l, hl⟩ := hu z hz
  let a := (B - cost p z) / ((∑ t, p t) + 1)
  have hs : 0 ≤ ∑ t, p t := sum_nonneg fun i _ => hp i
  have ha : 0 < a := div_pos (sub_pos.mpr hc) (by linarith)
  let w := fun t => z t + a
  have hw : z ≤ w := fun t => le_add_of_nonneg_right ha.le
  have hc' : cost p w ≤ B := by
    have he : a * ((∑ t, p t) + 1) = B - cost p z := div_mul_cancel₀ _ (by linarith)
    have he' : cost p w = cost p z + (∑ t, p t) * a := by
      simp [cost, w, mul_add, sum_add_distrib, sum_mul]
    nlinarith
  exact (hl w hw (lt_add_of_pos_right _ ha)).not_ge
    ((hx.2 w ⟨fun t => (hz t).trans (hw t), hc'⟩).trans h)

private lemma worker_bound {k : ℕ} {p z y : Fin k → ℝ} {E : ℝ} {d : (Fin k → ℝ) → ℝ}
    (hE : 0 < E) (hy : y ∈ supplySet d p E) (hz : z ∈ orthant k)
    (hd : StronglyIncreasing d) (h : d z ≤ d y) : cost p z ≤ E := by
  by_contra! hc
  let a := E / cost p z
  have ha : 0 < a := div_pos hE (hE.trans hc)
  have hb : a < 1 := (div_lt_one (hE.trans hc)).2 hc
  have hpos : ∃ l, 0 < z l := by
    by_contra! hn
    have he : z = 0 := funext fun l => le_antisymm (hn l) (hz l)
    simp [he, cost] at hc
    linarith
  obtain ⟨l,hl⟩ := hpos
  let w := fun t => z t * a
  have hw : w ∈ orthant k := fun t => mul_nonneg (hz t) ha.le
  have he : cost p w = E := by
    simp only [cost, w, ← mul_assoc, ← sum_mul]
    exact mul_div_cancel₀ _ (ne_of_gt (hE.trans hc))
  exact (hd w hw z (fun t => mul_le_of_le_one_right (hz t) hb.le)
    ⟨l,mul_lt_of_lt_one_right hl hb⟩).not_ge (h.trans (hy.2 w ⟨hw, he.ge⟩))


theorem solution {n m k : ℕ} (M : Market n m k) (hM : M.Standing) (hA2 : M.Assumption2)
    (hA3 : M.Assumption3) :
    ∃ (p : Fin k → ℝ) (x : Fin n → Fin k → ℝ) (y : Fin m → Fin k → ℝ), M.IsCE p x y := by
  classical
  obtain ⟨δ,hδ,hδ',hsmall⟩ := small M hA2
  let s := δ / ((∑ j, M.E j)+1)
  have hE (j) := hM.2.2.2.2.1 j
  have hsum := sum_nonneg (fun j (_ : j ∈ Finset.univ) => (hE j).le)
  have hs : 0 < s := div_pos hδ (by linarith)
  have hs' : s*((∑ j, M.E j)+1)=δ := div_mul_cancel₀ _ (by linarith)
  have hinc (j) : s * M.E j < δ := by
    have H := single_le_sum (s := Finset.univ) (fun t _ => (hE t).le) (mem_univ j)
    nlinarith [mul_le_mul_of_nonneg_left H hs.le]
  obtain ⟨p,x,y,hp,hprice,hx,hy⟩ := truncated M hM hA2 s ((m:ℝ)+1) hs (by positivity)
    (fun j => (hinc j).trans hδ')
  have hcost : cost p (excess x y) ≤ 0 := by
    rw [excess_cost,sub_nonpos]
    calc
      _ ≤ ∑ i, s*M.B i := sum_le_sum fun i _ => (hx i).2.1
      _ = ∑ j, s*M.E j := by rw [← mul_sum,← mul_sum,hM.2.2.2.2.2]
      _ ≤ _ := sum_le_sum fun j _ => (hy j).2.1
  have hclear (l) : ∑ i, x i l ≤ ∑ j, y j l := by
    have H := (hprice (Pi.single l 1) (single_mem_stdSimplex _ _)).trans hcost
    simpa [cost,Pi.single_apply,ite_mul,excess] using H
  have hx' (i) : x i ∈ demandSet (M.u i) p (s*M.B i) := by
    apply uncap_user (hA2.1 i).2.2 (hx i).1 _ (hx i).2.1 (hx i).2.2
    intro l
    have h₁ := single_le_sum (s := Finset.univ) (fun t _ => (hx t).1.1 l) (mem_univ i)
    have h₂ := sum_le_sum (s := Finset.univ) (fun j _ => (hy j).1.2 l)
    change (∑ j, y j l) ≤ ∑ _ : Fin m, (1 : ℝ) at h₂
    simp at h₂
    linarith [hclear l]
  have hy' (j) : y j ∈ supplySet (M.d j) p (s*M.E j) := by
    refine ⟨⟨(hy j).1.1,(hy j).2.1⟩,?_⟩
    intro z hz
    by_cases h : z ∈ box 1
    · exact (hy j).2.2 z h hz.2
    · have hn : ¬ ∀ l, z l ≤ 1 := fun H => h ⟨hz.1,H⟩
      push Not at hn
      obtain ⟨l,hl⟩ := hn
      have hδc : cost p (fun _ => δ) = δ := by simp [cost,← sum_mul,hp.2]
      have H := (hy j).2.2 (fun _ => δ) ⟨fun _ => hδ.le,fun _ => hδ'.le⟩
        ((hinc j).le.trans hδc.ge)
      have H' : axis l ≤ z := by
        intro r
        by_cases he : r=l
        · subst r; simpa [axis] using hl.le
        · simpa [axis,he] using hz.1 r
      exact H.trans ((hsmall j l).trans ((hA2.2 j).2.1 _ (fun t => by
        dsimp [axis]; split <;> norm_num) _ H' ⟨l,by simpa [axis] using hl⟩)).le
  have hp' (l) : 0 < p l := by
    by_contra! hn
    have hz := le_antisymm hn (hp.1 l)
    obtain ⟨i,hi⟩ := hA3 l
    let z := fun t => x i t + if t=l then 1 else 0
    have hle : x i ≤ z := by intro t; dsimp [z]; split <;> linarith
    have hc : cost p z = cost p (x i) := by simp [cost,z,mul_add,mul_ite,sum_add_distrib,hz]
    have H := hi _ (hx i).1.1 z hle (by simp [z])
    exact H.not_ge ((hx' i).2 _ ⟨fun t => ((hx i).1.1 t).trans (hle t),hc ▸ (hx i).2.1⟩)
  have hb (i) := user_bound hp.1 (hx' i) (hx i).1.1 (hA2.1 i).2.1 le_rfl
  have he (j) := worker_bound (mul_pos hs (hE j)) (hy' j) (hy j).1.1 (hA2.2 j).2.1 le_rfl
  have hex : cost p (excess x y) = 0 := by
    rw [excess_cost]
    simp_rw [fun i => le_antisymm (hx i).2.1 (hb i),fun j => le_antisymm (he j) (hy j).2.1,
      ← mul_sum,hM.2.2.2.2.2,sub_self]
  have hfinal (l) : ∑ i, x i l = ∑ j, y j l := by
    have H := (sum_eq_zero_iff_of_nonpos (s := Finset.univ) (f := fun l => p l * excess x y l)
      (fun l _ => mul_nonpos_of_nonneg_of_nonpos (hp.1 l) (sub_nonpos.mpr (hclear l)))).mp hex l (mem_univ _)
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (hp' l).ne')
  let q := fun l => p l / s
  have eqc (z : V k) : cost q z * s = cost p z := by
    unfold cost
    rw [sum_mul]
    apply sum_congr rfl
    intro l _
    dsimp [q]
    field_simp
  refine ⟨q,x,y,fun l => div_nonneg (hp.1 l) hs.le,?_,?_,hfinal⟩
  · intro i
    have H (z : V k) : cost q z ≤ M.B i ↔ cost p z ≤ s*M.B i := by
      rw [← eqc,mul_comm s,mul_le_mul_iff_left₀ hs]
    exact ⟨⟨(hx i).1.1,(H _).2 (hx i).2.1⟩,fun z hz => (hx' i).2 _ ⟨hz.1,(H _).1 hz.2⟩⟩
  · intro j
    have H (z : V k) : M.E j ≤ cost q z ↔ s*M.E j ≤ cost p z := by
      rw [← eqc,mul_comm s,mul_le_mul_iff_left₀ hs]
    exact ⟨⟨(hy j).1.1,(H _).2 (hy j).2.1⟩,fun z hz => (hy' j).2 _ ⟨hz.1,(H _).1 hz.2⟩⟩
