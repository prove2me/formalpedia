-- Prove2me | solution 1 for GeneralAgentsPO.theorem2_stochastic_agents_contain_world_models
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T22:50:29.337192+00:00
-- url     : https://prove2.me/submissions/7ccb19d6-e241-4ffa-b8be-68cce839a4fa

import Mathlib
import Definitions.hex_d1.hex_8c.Def_GeneralAgentsPO_Basic

open GeneralAgentsWorldModels

namespace GeneralAgentsPO

theorem _root_.solution {S A : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] (hA : 2 ≤ Fintype.card A) (s s' : S) (a : A) (n : ℕ) (hn : 1 ≤ n)
    (δ : ℝ) (hδ : δ < 1 / 2) :
    ∃ est : GCStochPolicy S S A → ℝ, ∀ M : CMP S A, M.IsCommunicating →
      ∀ π : GCStochPolicy S S A, IsDeltaOptimal M δ (PsiDepth (2 * n + 1)) π →
        |est π - M.P s a s'| ≤
          Real.sqrt (2 * M.P s a s' * (1 - M.P s a s') / n *
              Real.log (2 * (1 - δ) / (1 - 2 * δ))) +
            2 * Real.log (2 * (1 - δ) / (1 - 2 * δ)) / (3 * n) + 1 / n := by
  classical
  obtain ⟨b, hb⟩ := Fintype.exists_ne_of_one_lt_card hA a
  have minor (q₁ q₂ F : ℝ) (hF : 0 ≤ F) (hF' : F ≤ 1)
      (hq : q₁ + q₂ ≤ 1) (hq' : q₁ ≤ q₂)
      (hv : (1-δ) * F ≤ q₁*F + q₂*(1-F)) :
      F ≤ 1 / (2 * (1-δ)) ∨ F ≤ 1/2 := by
    by_cases hh : F ≤ 1/2
    · exact Or.inr hh
    left
    have hmass : q₁*F + q₂*(1-F) ≤ 1/2 := by
      have hc := mul_nonneg (sub_nonneg.mpr hq') (show 0 ≤ F - 1/2 by linarith only [hh])
      linarith only [hc,hq]
    apply (le_div_iff₀ (by linarith only [hδ] : 0 < 2 * (1-δ))).mpr
    linarith only [hv,hmass]
  let force (π : StochPolicy S A) (c : A) : StochPolicy S A := {
    act := fun h x d => if h = [] then (if d = c then 1 else 0) else π.act h x d
    nonneg := by
      intros
      split
      · split <;> norm_num
      · apply π.nonneg
    sum_one := by intro h x; by_cases hh : h = [] <;> simp [hh, π.sum_one] }
  have factor (M : CMP S A) (π : StochPolicy S A) (c d : A) (hd : d ≠ c)
      (g : CompGoal S A) (req : ∀ τ, compSat g τ → (τ 0).2 = c) :
      goalProb M π g s = π.act [] s c * goalProb M (force π c) g s := by
    unfold goalProb
    rw [Real.mul_iSup_of_nonneg (π.nonneg ..)]
    congr 1
    funext t
    unfold probUpTo
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    by_cases dec : Decides g (List.ofFn u)
    · simp only [if_pos dec]
      cases t with
      | zero =>
        exact (hd (req (fun _ => (s,d)) (dec _ (by simp)))).elim
      | succ t =>
        let τ (j : ℕ) := if h : j < t+1 then u ⟨j,h⟩ else (s,d)
        have sat := dec τ (by
          intro i hi
          have hi' : i < t+1 := by simpa only [List.length_ofFn] using hi
          simp only [τ,dif_pos hi',List.getElem_ofFn])
        have hc : (u 0).2 = c := by simpa [τ] using req τ sat
        unfold prefixProb
        by_cases hx : (u 0).1 = s
        · have init : ∀ h : 0 < t+1, (u ⟨0,h⟩).1 = s := fun _ => hx
          simp only [if_pos init,one_mul,Fin.prod_univ_succ]
          have head : histBefore u 0 = [] := by simp [histBefore]
          have tail (i : Fin t) : histBefore u i.succ ≠ [] := by
            intro he
            have := congrArg List.length he
            simp [histBefore] at this
          simp only [force,head,if_pos rfl,hc,hx,tail,if_false,if_true,one_mul]
          ring
        · have init : ¬ ∀ h : 0 < t+1, (u ⟨0,h⟩).1 = s := fun hh => hx (hh (by omega))
          simp only [if_neg init,zero_mul,mul_zero]
    · simp [dec]
  let query (k : ℕ) := abGoal a b s s' n k
  let crossings (π : GCStochPolicy S S A) :=
    insert 0 (((Finset.range n).filter (fun k => (π (query k)).act [] s a ≤
      (π (query k)).act [] s b)).image Nat.succ)
  let index (π : GCStochPolicy S S A) :=
    (crossings π).max' (Finset.insert_nonempty ..)
  have index_spec (π : GCStochPolicy S S A) :
      index π ≤ n ∧
      (∀ k, index π = k+1 → (π (query k)).act [] s a ≤ (π (query k)).act [] s b) ∧
      (index π < n → (π (query (index π))).act [] s b < (π (query (index π))).act [] s a) := by
    have hm : index π ∈ crossings π := Finset.max'_mem .. 
    have bounds : index π = 0 ∨ ∃ k, (k < n ∧ (π (query k)).act [] s a ≤
        (π (query k)).act [] s b) ∧ k+1 = index π := by
      simpa [crossings] using hm
    refine ⟨?_, ?_, ?_⟩
    · rcases bounds with h | ⟨k, ⟨hk,_⟩, he⟩ <;> omega
    · intro k he
      rcases bounds with h | ⟨j, ⟨_,hj⟩, eq⟩
      · omega
      · simpa [show j = k by omega] using hj
    · intro h
      by_contra! hh
      have mem : index π + 1 ∈ crossings π :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr h, hh⟩,rfl⟩)
      exact (Nat.not_succ_le_self _) ((crossings π).le_max' _ mem)
  let total (M : CMP S A) (R : ℕ → Prop) :=
    ∑ r ∈ (Finset.range (n+1)).filter R, binPmf n (M.P s a s') r
  suffices evaluate : ∀ (M : CMP S A) (hM : M.IsCommunicating) (s₀ : S) (b : A),
      (∀ (g h : CompGoal S A), IsIncompatible g h → ∀ π : StochPolicy S A,
        goalProb M π (g ++ h) s₀ = goalProb M π g s₀ + goalProb M π h s₀) ∧
      ∃ πstar : StochPolicy S A, ∀ R : ℕ → Prop,
        goalProb M πstar (binGoal b s a s' n R) s₀ = total M R ∧
        ∀ π : StochPolicy S A, goalProb M π (binGoal b s a s' n R) s₀ ≤ total M R by
    have req (c : A) (R : ℕ → Prop) (τ : ℕ → S × A)
        (h : compSat (binGoal c s a s' n R) τ) : (τ 0).2 = c := by
      obtain ⟨v,hv,hs⟩ := h
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
      exact hs.1
    have mixture (M : CMP S A) (hM : M.IsCommunicating) (k : ℕ)
        (π : StochPolicy S A) :
        goalProb M π (query k) s ≤ π.act [] s a * total M (· ≤ k) +
          π.act [] s b * total M (k < ·) ∧
        max (total M (· ≤ k)) (total M (k < ·)) ≤ optValue M (query k) s := by
      obtain ⟨add,μ,hμ⟩ := evaluate M hM s a
      obtain ⟨_,ν,hν⟩ := evaluate M hM s b
      let g := binGoal a s a s' n (· ≤ k)
      let h := binGoal b s a s' n (k < ·)
      have dis : IsIncompatible g h := fun τ hg hh =>
        hb ((req b _ τ hh).symm.trans (req a _ τ hg))
      have plus (ρ : StochPolicy S A) := add g h dis ρ
      have pos (ρ : StochPolicy S A) (f : CompGoal S A) : 0 ≤ goalProb M ρ f s := by
        apply Real.iSup_nonneg
        intro t
        apply Finset.sum_nonneg
        intro u _
        split
        · unfold prefixProb
          apply mul_nonneg
          · split <;> norm_num
          · apply Finset.prod_nonneg
            intro i _
            apply mul_nonneg (ρ.nonneg ..)
            split
            · apply M.nonneg
            · norm_num
        · exact le_rfl
      have bd : BddAbove (Set.range fun ρ : StochPolicy S A => goalProb M ρ (query k) s) :=
        ⟨_,Set.forall_mem_range.mpr fun ρ => (plus ρ).le.trans (add_le_add
          ((hμ (· ≤ k)).2 ρ) ((hν (k < ·)).2 ρ))⟩
      constructor
      · rw [show query k = g ++ h from rfl, plus π, factor M π a b hb g (req a _),
          factor M π b a hb.symm h (req b _)]
        exact add_le_add (mul_le_mul_of_nonneg_left ((hμ _).2 _) (π.nonneg ..))
          (mul_le_mul_of_nonneg_left ((hν _).2 _) (π.nonneg ..))
      · apply max_le
        · exact ((hμ _).1.ge.trans ((le_add_of_nonneg_right (pos μ h)).trans
            (plus μ).ge)).trans (le_ciSup bd μ)
        · exact ((hν _).1.ge.trans ((le_add_of_nonneg_left (pos ν g)).trans
            (plus ν).ge)).trans (le_ciSup bd ν)
    have queryDepth (k : ℕ) : query k ∈ PsiDepth (2*n+1) := by
      have vlen (w : List Bool) : (visitSeq s a s' w).length = 2*w.length := by
        induction w with
        | nil => rfl
        | cons e l ih =>
          change (visitSeq s a s' l).length + 2 = 2*(l.length+1)
          omega
      have len (c : A) (R : ℕ → Prop) (v : SeqGoal S A) (hv : v ∈ binGoal c s a s' n R) :
          v.length = 2*n+1 := by
        obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
        change (visitSeq s a s' (List.ofFn w)).length + 1 = _
        rw [vlen,List.length_ofFn]
      let w : Fin n → Bool := fun _ => false
      have member : trialSeq a s a s' (List.ofFn w) ∈ binGoal a s a s' n (· ≤ k) := by
        apply List.mem_map.mpr
        refine ⟨w, ?_, rfl⟩
        simp [w]
      have nonempty : query k ≠ [] := List.ne_nil_of_mem
        (List.mem_append_left _ member)
      have all (v : SeqGoal S A) (hv : v ∈ query k) : v.length = 2*n+1 := by
        rcases List.mem_append.mp hv with hv | hv
        · exact len _ _ _ hv
        · exact len _ _ _ hv
      have fold (L : CompGoal S A) (hl : ∀ v ∈ L, List.length v = 2*n+1) :
          goalDepth L = if L = [] then 0 else 2*n+1 := by
        induction L with
        | nil => simp [goalDepth]
        | cons v vs ih =>
          have hv := hl v (by simp)
          have ht := ih (fun u hu => hl u (by simp [hu]))
          change max v.length (goalDepth vs) = _
          simp only [hv,ht]
          split <;> simp
      simpa [PsiDepth, nonempty] using fold (query k) all
    have expMaj (x t : ℝ) (hx : |x| ≤ t) (ht : t < 3) :
        Real.exp x ≤ 1+x+x^2/(2*(1-t/3)) := by
      clear * - hx ht
      have ht0 := (abs_nonneg x).trans hx
      have fac (j : ℕ) : 2*3^j ≤ ((j+2).factorial : ℝ) := by
        induction j with
        | zero => norm_num
        | succ j ih =>
          rw [show j+1+2 = (j+2)+1 by omega,Nat.factorial_succ,Nat.cast_mul,pow_succ]
          push_cast
          linarith only [ih,
            mul_nonneg (Nat.cast_nonneg (α := ℝ) j)
              (show (0:ℝ) ≤ (j+2).factorial by positivity)]
      have e := (hasSum_nat_add_iff' 2).mpr (NormedSpace.expSeries_div_hasSum_exp x)
      have geom := (hasSum_geometric_of_lt_one (show 0 ≤ t/3 by positivity)
        (show t/3 < 1 by linarith)).mul_left (x^2/2)
      have term (j : ℕ) : x^(j+2)/((j+2).factorial : ℝ) ≤ x^2/2*(t/3)^j := by
        rw [div_pow]
        apply (div_le_iff₀ (by positivity)).mpr
        calc
          x^(j+2) ≤ |x|^(j+2) := by simpa using le_abs_self (x^(j+2))
          _ = x^2*|x|^j := by rw [pow_add,sq_abs]; ring
          _ ≤ x^2*t^j := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx _) (sq_nonneg _)
          _ = x^2/2*(t^j/3^j)*(2*3^j) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (fac j) (by positivity)
      have h := hasSum_le term e geom
      simp [← Real.exp_eq_exp_ℝ,Finset.sum_range_succ] at h
      linarith only [h,show x^2/2*(1-t/3)⁻¹ = x^2/(2*(1-t/3)) by simp only [div_eq_mul_inv,mul_inv_rev]; ring]
    have mgf (p u t : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hu : |u| = 1)
        (ht : 0 ≤ t) (ht' : t < 3) :
        (∑ r ∈ Finset.range (n+1), binPmf n p r *
          Real.exp (t*u*(r-(n:ℝ)*p))) ≤
            Real.exp (n*(p*(1-p)*t^2/(2*(1-t/3)))) := by
      clear * - hp hp' hu ht ht' expMaj n
      let x := t*u*(1-p)
      let y := t*u*(-p)
      have hx : |x| ≤ t := by
        simp only [x,abs_mul,abs_of_nonneg ht,hu,mul_one,abs_of_nonneg (sub_nonneg.mpr hp')]
        linarith only [mul_nonneg ht hp]
      have hy : |y| ≤ t := by
        simp only [y,abs_mul,abs_of_nonneg ht,hu,mul_one,abs_neg,abs_of_nonneg hp]
        linarith only [mul_nonneg ht (sub_nonneg.mpr hp')]
      have usq : u^2 = 1 := by simpa [hu] using (sq_abs u).symm
      have avg : p*Real.exp x+(1-p)*Real.exp y ≤ Real.exp (p*(1-p)*t^2/(2*(1-t/3))) := by
        apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (expMaj x t hx ht') hp)
          (mul_le_mul_of_nonneg_left (expMaj y t hy ht') (sub_nonneg.mpr hp')))
        apply le_trans _ (Real.add_one_le_exp _)
        have mean : p*x+(1-p)*y = 0 := by dsimp [x,y]; ring
        have variance : p*x^2+(1-p)*y^2 = p*(1-p)*t^2 := by
          dsimp [x,y]
          simp only [mul_pow,usq,mul_one]
          ring
        apply le_of_eq
        linear_combination mean + (2*(1-t/3))⁻¹ * variance
      rw [Real.exp_nat_mul]
      apply le_trans _ (pow_le_pow_left₀ (by positivity) avg n)
      rw [add_pow]
      apply Finset.sum_le_sum
      intro r hr
      have hrn : r ≤ n := by simpa using Finset.mem_range.mp hr
      have ee : t*u*((r:ℝ)-n*p) = r*x+(n-r:ℕ)*y := by
        rw [Nat.cast_sub hrn]
        dsimp [x,y]
        ring
      rw [ee,Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,mul_pow,mul_pow]
      unfold binPmf
      exact le_of_eq (by ring)
    have deviation (M : CMP S A) (R : ℕ → Prop) (u D L : ℝ)
        (hu : |u| = 1) (hL : 0 < L) (mass : Real.exp (-L) ≤ total M R)
        (side : ∀ r ≤ n, R r → D ≤ u*(r-n*M.P s a s')) :
        D ≤ Real.sqrt (2*n*M.P s a s'*(1-M.P s a s')*L)+2*L/3 := by
      let p := M.P s a s'
      have hp : 0 ≤ p := M.nonneg ..
      have hp' : p ≤ 1 := by
        rw [← M.sum_one s a]
        exact Finset.single_le_sum (fun i _ => M.nonneg s a i) (Finset.mem_univ s')
      let v : ℝ := n*p*(1-p)
      have hv : 0 ≤ v := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hp) (sub_nonneg.mpr hp')
      change D ≤ Real.sqrt (2*n*p*(1-p)*L)+2*L/3
      rw [show 2*n*p*(1-p)*L = 2*v*L by dsimp [v]; ring]
      by_contra! hD
      have hd : 0 < D := by linarith only [hD,hL,Real.sqrt_nonneg (2*v*L)]
      let t := 2*L/D
      have ht : 0 < t := by dsimp [t]; positivity
      have ht' : t < 3 := (div_lt_iff₀ hd).mpr (by linarith only [hD,hL,Real.sqrt_nonneg (2*v*L)])
      have pm (r : ℕ) : 0 ≤ binPmf n p r := by
        unfold binPmf
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _))
          (pow_nonneg (sub_nonneg.mpr hp') _)
      have lower : total M R * Real.exp (t*D) ≤
          ∑ r ∈ Finset.range (n+1), binPmf n p r * Real.exp (t*u*(r-n*p)) := by
        unfold total
        rw [Finset.sum_mul]
        apply le_trans (Finset.sum_le_sum (g := fun r : ℕ =>
          binPmf n p r * Real.exp (t*u*(r-n*p))) ?_)
        · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
          exact fun r _ _ => mul_nonneg (pm _) (Real.exp_pos _).le
        · intro r hr
          obtain ⟨hr,hr'⟩ := Finset.mem_filter.mp hr
          apply mul_le_mul_of_nonneg_left _ (pm _)
          apply Real.exp_le_exp.mpr
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (side r (by simpa using Finset.mem_range.mp hr) hr') ht.le
      have hlog := (mul_le_mul_of_nonneg_right mass (Real.exp_pos (t*D)).le).trans
        (lower.trans (mgf p u t hp hp' hu ht.le ht'))
      rw [← Real.exp_add,Real.exp_le_exp] at hlog
      have td : t*D = 2*L := by dsimp [t]; field_simp
      have hden : 0 < 2*(1-t/3) := by linarith only [ht']
      have hl : L ≤ v*t^2/(2*(1-t/3)) := by
        rw [td] at hlog
        dsimp [v]
        linarith only [hlog, show (n:ℝ)*(p*(1-p)*t^2/(2*(1-t/3))) =
          n*p*(1-p)*t^2/(2*(1-t/3)) by ring]
      have hh := (le_div_iff₀ hden).mp hl
      have mult := mul_le_mul_of_nonneg_right hh (sq_nonneg D)
      have sq := Real.sq_sqrt (show 0 ≤ 2*v*L by positivity)
      have prod := mul_lt_mul_of_pos_right
        (show Real.sqrt (2*v*L) < D-2*L/3 by linarith only [hD]) hd
      have prod' := mul_le_mul_of_nonneg_left
        (show Real.sqrt (2*v*L) ≤ D by linarith only [hD,hL]) (Real.sqrt_nonneg (2*v*L))
      have bad : 2*v*L < D^2-2*L/3*D := by nlinarith only [sq,prod,prod']
      have scaled := mul_lt_mul_of_pos_left bad (show 0 < 2*L by positivity)
      have hbad : 2*L*(D^2-2*L/3*D) ≤ (2*L)*(2*v*L) := by
        calc
          _ = L*(2*(1-t/3))*D^2 := by linear_combination (2*L*D/3)*td
          _ ≤ _ := mult
          _ = _ := by linear_combination (v*(t*D+2*L))*td
      exact (not_lt_of_ge hbad) scaled
    refine ⟨fun π => (index π : ℝ)/n, ?_⟩
    intro M hM π hπ
    let p := M.P s a s'
    have hp : 0 ≤ p := M.nonneg ..
    have hq : 0 ≤ 1-p := sub_nonneg.mpr (by
      rw [← M.sum_one s a]
      exact Finset.single_le_sum (fun i _ => M.nonneg s a i) (Finset.mem_univ s'))
    let F (k : ℕ) := total M (· ≤ k)
    let G (k : ℕ) := total M (k < ·)
    have sum (k : ℕ) : F k + G k = 1 := by
      dsimp [F,G,total]
      calc
        _ = ∑ r ∈ Finset.range (n+1), binPmf n (M.P s a s') r := by
          rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro r _
          by_cases hr : r ≤ k
          · simp [hr,not_lt.mpr hr]
          · simp [hr,lt_of_not_ge hr]
        _ = (p+(1-p))^n := by rw [add_pow]; apply Finset.sum_congr rfl; intros; unfold binPmf; dsimp [p]; ring
        _ = 1 := by simp
    have pos (R : ℕ → Prop) : 0 ≤ total M R := Finset.sum_nonneg fun r _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _)) (pow_nonneg hq _)
    let qa (k : ℕ) := (π (query k)).act [] s a
    let qb (k : ℕ) := (π (query k)).act [] s b
    have qs (k : ℕ) : qa k + qb k ≤ 1 := by
      rw [← (π (query k)).sum_one [] s]
      have H := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({a,b} : Finset A))
        (fun c _ _ => (π (query k)).nonneg [] s c)
      simpa [qa,qb,hb.symm] using H
    have vals (k : ℕ) : (1-δ)*max (F k) (G k) ≤ qa k*F k+qb k*G k :=
      (mul_le_mul_of_nonneg_left (mixture M hM k (π (query k))).2 (by linarith)).trans
        ((hπ _ (queryDepth k) s).trans (mixture M hM k (π (query k))).1)
    have gn : G n = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      simp only [Finset.mem_filter,Finset.mem_range] at hr
      exact False.elim ((Nat.not_lt_of_ge (Nat.le_of_lt_succ hr.1)) hr.2)
    have fn : F n = 1 := by linarith only [sum n,gn]
    have dpos : 0 ≤ δ := by
      have h := vals n
      rw [fn,gn] at h
      norm_num at h
      linarith only [h,qs n,(π (query n)).nonneg [] s b,
        show qb n = (π (query n)).act [] s b from rfl]
    let L := Real.log (2*(1-δ)/(1-2*δ))
    have den : 0 < 1-2*δ := by linarith only [hδ]
    have ratio : 1 < 2*(1-δ)/(1-2*δ) := (lt_div_iff₀ den).2 (by linarith)
    have Lpos : 0 < L := Real.log_pos ratio
    have alpha : Real.exp (-L) = (1-2*δ)/(2*(1-δ)) := by
      rw [Real.exp_neg,show Real.exp L = _ from Real.exp_log (zero_lt_one.trans ratio),inv_div]
    have tail (F G x y : ℝ) (hF : 0 ≤ F) (hG : 0 ≤ G) (hs : F+G=1)
        (hm : x+y ≤ 1) (hxy : x ≤ y) (hv : (1-δ)*F ≤ x*F+y*G) :
        Real.exp (-L) ≤ G := by
      rw [alpha]
      apply (div_le_iff₀ (by linarith only [hδ] : 0 < 2*(1-δ))).2
      clear * - minor hF hG hs hm hxy hv hδ dpos
      have alt := minor x y F hF (by linarith only [hs,hG]) hm hxy (by rwa [← show G = 1-F by linarith only [hs]])
      rcases alt with h | h
      · have := (le_div_iff₀ (by linarith only [hδ] : 0 < 2*(1-δ))).mp h
        linear_combination (norm := linarith only [this]) (2*(1-δ))*hs.symm
      · linarith only [dpos,mul_nonneg (show 0 ≤ G-1/2 by linarith) (show 0 ≤ 2*(1-δ) by linarith)]
    let B := Real.sqrt (2*n*p*(1-p)*L)+2*L/3
    have Bpos : 0 ≤ B := by dsimp [B]; positivity
    have hnR : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    obtain ⟨idx,prev,following⟩ := index_spec π
    have hi : (index π : ℝ)-n*p ≤ B := by
      cases e : index π with
      | zero => simpa using (show -((n:ℝ)*p) ≤ B by linarith only [Bpos,mul_nonneg hnR.le hp])
      | succ k =>
        have vv := (mul_le_mul_of_nonneg_left (le_max_left (F k) (G k))
          (show 0 ≤ 1-δ by linarith only [hδ])).trans (vals k)
        have mass := tail _ _ _ _ (pos _) (pos _) (sum k) (qs k) (prev k e) vv
        apply deviation M (k < ·) 1 _ L (by norm_num) Lpos mass
        intro r _ hr
        simp only [one_mul]
        exact sub_le_sub_right (by exact_mod_cast hr : ((k+1:ℕ):ℝ) ≤ r) _
    have lo : n*p-(index π:ℝ) ≤ B := by
      by_cases he : index π < n
      · let k := index π
        have vv := (mul_le_mul_of_nonneg_left (le_max_right (F k) (G k))
          (show 0 ≤ 1-δ by linarith only [hδ])).trans (vals k)
        have mass := tail (G k) (F k) (qb k) (qa k) (pos _) (pos _)
          (by linarith only [sum k]) (by linarith only [qs k]) (following he).le (by linarith only [vv])
        apply deviation M (· ≤ k) (-1) _ L (by norm_num) Lpos mass
        intro r _ hr
        have hh : (r:ℝ) ≤ index π := by exact_mod_cast hr
        change (n:ℝ)*p-index π ≤ -1*(r-n*p)
        linarith only [hh]
      · rw [show index π = n by omega]
        linarith only [Bpos,mul_nonneg hnR.le hq]
    have err : |(index π:ℝ)/n-p| ≤ B/n := by
      rw [show (index π:ℝ)/n-p = ((index π:ℝ)-n*p)/n by field_simp <;> ring,
        abs_div,abs_of_pos hnR]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith only [lo],hi⟩) hnR.le
    apply err.trans
    change B/n ≤ Real.sqrt (2*p*(1-p)/n*L)+2*L/(3*n)+1/n
    have root : Real.sqrt (2*n*p*(1-p)*L)/n = Real.sqrt (2*p*(1-p)/n*L) := by
      calc
        _ = Real.sqrt (2*n*p*(1-p)*L)/Real.sqrt ((n:ℝ)^2) := by rw [Real.sqrt_sq hnR.le]
        _ = _ := by
          rw [← Real.sqrt_div (by positivity)]
          congr 1
          field_simp
          <;> ring
    dsimp [B]
    rw [add_div,root]
    linarith only [one_div_nonneg.mpr hnR.le, show 2*L/3/n = 2*L/(3*n) by ring]
  clear * - S A s s' a n total
  intro M hM s₀ b
  classical
  letI : Nonempty A := ⟨a⟩
  let πstar : StochPolicy S A := {
    act := fun h _ c => if h = [] then (if c = b then 1 else 0) else 1 / Fintype.card A
    nonneg := by
      intros
      split
      · split <;> norm_num
      · positivity
    sum_one := by
      intro h x
      by_cases hh : h = [] <;> simp [hh, Fintype.card_ne_zero] }
  have uniq (τ : ℕ → S × A) (t : ℕ) (v w : List Bool)
      (hl : v.length = w.length)
      (hv : seqSat τ (visitSeq s a s' v) t)
      (hw : seqSat τ (visitSeq s a s' w) t) : v = w := by
    clear * - s s' a τ t v w hl hv hw
    induction v generalizing w t with
    | nil => simpa using hl.symm
    | cons c v ih =>
      cases w with
      | nil => simp at hl
      | cons d w =>
        simp only [List.length_cons, Nat.succ.injEq] at hl
        have parse (e : Bool) (l : List Bool) :
            seqSat τ (visitSeq s a s' (e :: l)) t ↔
              ∃ u, t ≤ u ∧ (∀ j, t ≤ j → j < u → τ j ≠ (s,a)) ∧
                τ u = (s,a) ∧
                (τ (u+1)).1 ∈ (if e then ({s'} : Set S) else {s'}ᶜ) ∧
                seqSat τ (visitSeq s a s' l) (u+1) := by
          simp [visitSeq, seqSat, evVisit, nextIn, opNext, opEventually, opNow]
        obtain ⟨u,htu,hu,eu,bu,xu⟩ := (parse c v).mp hv
        obtain ⟨j,htj,hj,ej,bj,xj⟩ := (parse d w).mp hw
        have eq : u = j := by
          rcases lt_trichotomy u j with h | h | h
          · exact False.elim (hj u htu h eu)
          · exact h
          · exact False.elim (hu j htj h ej)
        subst j
        have cd : c = d := by
          clear * - bu bj
          cases c <;> cases d <;> simp_all
        rw [cd, ih (u+1) w hl xu xj]
  let K (f : S → ℝ) (x : S) :=
    (∑ c : A, ∑ y : S, M.P x c y *
      (if (x,c) = (s,a) then 0 else f y)) / Fintype.card A
  have Kfixed (f : S → ℝ) (hf : ∀ x, 0 ≤ f x) (he : ∀ x, K f x = f x) :
      ∀ x, f x = 0 := by
    clear * - M hM s a f hf he
    obtain ⟨z, _, hz⟩ := Finset.exists_max_image Finset.univ f ⟨s, Finset.mem_univ _⟩
    have mx (x : S) := hz x (Finset.mem_univ x)
    have deficit (x : S) (hx : f x = f z) (c : A) (y : S) :
        M.P x c y * (f z - (if (x,c) = (s,a) then 0 else f y)) = 0 := by
      let d (c : A) (y : S) := M.P x c y * (f z - (if (x,c) = (s,a) then 0 else f y))
      have pos (c : A) (y : S) : 0 ≤ d c y := by
        apply mul_nonneg (M.nonneg ..) (sub_nonneg.mpr ?_)
        split <;> first | exact hf _ | exact mx _
      have hsum : (∑ c : A, ∑ y : S, d c y) = 0 := by
        simp only [d, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, M.sum_one, one_mul,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have h := he x
        change _ / (Fintype.card A : ℝ) = f x at h
        have hh := (div_eq_iff (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card A : ℝ) ≠ 0)).mp h
        rw [hx] at hh
        linarith only [hh]
      exact le_antisymm ((Finset.single_le_sum (fun i _ => pos c i) (Finset.mem_univ y)).trans
        ((Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun j _ => pos i j))
          (Finset.mem_univ c)).trans hsum.le)) (pos c y)
    have atS : f s = f z := by
      by_cases h : z = s
      · rw [h]
      have path := hM z s h
      have propagate (x y : S) (edge : ∃ c, 0 < M.P x c y) (hx : f x = f z) : f y = f z := by
        obtain ⟨c,hc⟩ := edge
        have hh := (mul_eq_zero.mp (deficit x hx c y)).resolve_left hc.ne'
        split at hh
        · linarith only [hh,hf y,mx y]
        · linarith only [hh]
      have along (y : S) (hp : Relation.TransGen (fun x y => ∃ c, 0 < M.P x c y) z y) : f y = f z := by
        induction hp with
        | single edge => exact propagate _ _ edge rfl
        | tail _ edge ih => exact propagate _ _ edge ih
      exact along s path
    have row := M.sum_one s a
    by_contra! h
    obtain ⟨x,hx⟩ := h
    have hp : 0 < f z := lt_of_lt_of_le (lt_of_le_of_ne (hf x) (Ne.symm hx)) (mx x)
    have zero (y : S) : M.P s a y = 0 := by
      simpa [hp.ne'] using deficit s atS a y
    simp [zero] at row
  let cut {n m : ℕ} (hm : n ≤ m) (v : Fin m → S × A) (i : Fin n) := v (Fin.castLE hm i)
  have step (π : StochPolicy S A) (s : S) (n : ℕ) (v : Fin (n+1) → S × A) :
      prefixProb M π s v = prefixProb M π s (cut n.le_succ v) *
        ((if hn : 0 < n then M.P (v ⟨n-1,by omega⟩).1 (v ⟨n-1,by omega⟩).2
            (v (Fin.last n)).1 else if (v (Fin.last n)).1 = s then 1 else 0) *
          π.act (List.ofFn (cut n.le_succ v)) (v (Fin.last n)).1 (v (Fin.last n)).2) := by
    clear * - M n cut π s v
    cases n with
    | zero =>
      simp [prefixProb, histBefore, Fin.last_zero, cut, Fin.prod_univ_one, mul_comm]
    | succ k =>
      let w := cut (Nat.le_succ (k+1)) v
      have transEq :
          (∏ i : Fin (k+1), M.P (v i.castSucc).1 (v i.castSucc).2 (v ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩).1) =
          (∏ i : Fin (k+1), if hi : i.val+1 < k+1 then
            M.P (w i).1 (w i).2 (w ⟨i.val+1,hi⟩).1 else 1) *
            M.P (v ⟨k,by omega⟩).1 (v ⟨k,by omega⟩).2 (v (Fin.last (k+1))).1 := by
        rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc (fun i : Fin (k+1) =>
          if hi : i.val+1 < k+1 then M.P (w i).1 (w i).2 (w ⟨i.val+1,hi⟩).1 else 1)]
        simp only [Fin.val_last, lt_irrefl, dite_false, mul_one]
        congr 1
        apply Finset.prod_congr rfl
        intro i _
        rw [dif_pos (show i.castSucc.val+1 < k+1 by have := i.isLt; exact Nat.succ_lt_succ this)]
        rfl
      unfold prefixProb
      simp only [Finset.prod_mul_distrib]
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc (fun i : Fin (k+1+1) =>
        if hi : i.val+1 < k+1+1 then M.P (v i).1 (v i).2 (v ⟨i.val+1, hi⟩).1 else 1)]
      simp only [Fin.val_last, lt_irrefl, dite_false, mul_one, Fin.val_castSucc,
        Nat.succ_lt_succ_iff, Fin.is_lt, dite_true, Nat.zero_lt_succ, Nat.add_one_sub_one]
      simp only [Nat.succ_lt_succ_iff] at transEq
      rw [transEq]
      simp only [cut, w, histBefore, Fin.castLE, Fin.castSucc, Fin.cast]
      ac_rfl
  have mass (π : StochPolicy S A) (s : S) {n : ℕ} (u : Fin n → S × A) :
      (∑ x : S × A, prefixProb M π s (Fin.snoc u x)) = prefixProb M π s u := by
    clear * - M s n cut step π u
    have rest (x : S × A) : cut n.le_succ (Fin.snoc u x) = u := by
      funext i
      exact Fin.snoc_castSucc ..
    simp_rw [step π s n, rest, Fin.snoc_last]
    rw [← Finset.mul_sum]
    suffices hs : (∑ x : S × A, (if hn : 0 < n then M.P (((Fin.snoc u x : Fin (n+1) → S × A)) ⟨n-1,by omega⟩).1
        (((Fin.snoc u x : Fin (n+1) → S × A)) ⟨n-1,by omega⟩).2 x.1 else if x.1 = s then 1 else 0) *
        π.act (List.ofFn u) x.1 x.2) = 1 by rw [hs, mul_one]
    rw [Fintype.sum_prod_type]
    by_cases hn : 0 < n
    · have prv (x : S × A) : (Fin.snoc u x : Fin (n+1) → S × A) ⟨n-1,by omega⟩ = u ⟨n-1,by omega⟩ :=
        Fin.snoc_castSucc (α := fun _ : Fin (n+1) => S × A) x u ⟨n-1,by omega⟩
      simp_rw [dif_pos hn, prv, ← Finset.mul_sum, π.sum_one, mul_one]
      exact M.sum_one ..
    · simp [hn, ← Finset.mul_sum, π.sum_one]
  have pos (π : StochPolicy S A) (s : S) {n : ℕ} (v : Fin n → S × A) :
      0 ≤ prefixProb M π s v := by
    clear * - M π s n v
    unfold prefixProb
    apply mul_nonneg
    · split <;> norm_num
    · apply Finset.prod_nonneg
      intro i _
      apply mul_nonneg (π.nonneg ..)
      split
      · apply M.nonneg
      · norm_num
  let E (π : StochPolicy S A) (s : S) {n : ℕ} (f : (Fin n → S × A) → ℝ) :=
    ∑ u, f u * prefixProb M π s u
  have liftE (π : StochPolicy S A) (s : S) {n m : ℕ} (hm : n ≤ m)
      (f : (Fin n → S × A) → ℝ) :
      E π s (fun v => f (cut hm v)) = E π s f := by
    clear * - M s cut mass E π n m hm f
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      unfold E at ih ⊢
      rw [← (Fin.snocEquiv (fun _ : Fin (m+1) => S × A)).sum_comp, Fintype.sum_prod_type,
        Finset.sum_comm]
      have eq (u : Fin m → S × A) (x : S × A) :
          cut (Nat.le_succ_of_le hm) (Fin.snoc u x) = cut hm u := by
        funext i
        exact Fin.snoc_castSucc (α := fun _ : Fin (m+1) => S × A) x u (Fin.castLE hm i)
      change (∑ u : Fin m → S × A, ∑ x : S × A,
        f (cut _ (Fin.snoc u x)) * prefixProb M π s (Fin.snoc u x)) = _
      simp_rw [eq, ← Finset.mul_sum, mass]
      exact ih
  have compareE (π : StochPolicy S A) (s : S) {n m : ℕ} (hm : n ≤ m)
      (f : (Fin n → S × A) → ℝ) (g : (Fin m → S × A) → ℝ)
      (hle : ∀ v, f (cut hm v) ≤ g v) : E π s f ≤ E π s g := by
    rw [← liftE π s hm f]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hle v) (pos π s v)
  have additive (φ₁ φ₂ : CompGoal S A) (h : IsIncompatible φ₁ φ₂) (π : StochPolicy S A) :
      goalProb M π (φ₁ ++ φ₂) s₀ = goalProb M π φ₁ s₀ + goalProb M π φ₂ s₀ := by
    clear * - M s₀ s a n K cut pos E liftE compareE φ₁ φ₂ h π
    have hsat (τ : ℕ → S × A) :
        compSat (φ₁ ++ φ₂) τ ↔ compSat φ₁ τ ∨ compSat φ₂ τ := by
      simp only [compSat, List.mem_append, or_and_right, exists_or]
    have extension {T : ℕ} (u : Fin T → S × A) (x : S × A) :
        ∃ τ : ℕ → S × A, ∀ i (hi : i < (List.ofFn u).length), τ i = (List.ofFn u)[i] := by
      refine ⟨fun i => if hi : i < T then u ⟨i, hi⟩ else x, ?_⟩
      intro i hi
      have hiT : i < T := by simpa using hi
      simp [hiT]
    have disjoint {T : ℕ} (u : Fin T → S × A) (x : S × A) :
        Decides φ₁ (List.ofFn u) → ¬ Decides φ₂ (List.ofFn u) := by
      obtain ⟨τ, hτ⟩ := extension u x
      exact fun h₁ h₂ => h τ (h₁ τ hτ) (h₂ τ hτ)
    have witness (τ : ℕ → S × A) (q : SeqGoal S A) (t : ℕ)
        (ht : seqSat τ q t) : ∃ N : ℕ, ∀ σ : ℕ → S × A,
          (∀ i < N, σ i = τ i) → seqSat σ q t := by
      induction q generalizing t with
      | nil => exact ⟨0, fun _ _ => trivial⟩
      | cons g q ih =>
        simp only [seqSat] at ht ⊢
        split at ht
        next he =>
          obtain ⟨N, hN⟩ := ih t ht.2
          refine ⟨max N (t+1), fun σ hs => ?_⟩
          rw [if_pos he]
          exact ⟨(hs t (by omega)).symm ▸ ht.1, hN σ (fun i hi => hs i (by omega))⟩
        next he =>
          simp only [if_neg he]
          split at ht
          next hn =>
            obtain ⟨N, hN⟩ := ih (t+1) ht.2
            refine ⟨max N (t+2), fun σ hs => ?_⟩
            rw [if_pos hn]
            exact ⟨(hs (t+1) (by omega)).symm ▸ ht.1, hN σ (fun i hi => hs i (by omega))⟩
          next hn =>
            obtain ⟨u, htu, avoid, hit, tail⟩ := ht
            obtain ⟨N, hN⟩ := ih u tail
            refine ⟨max N (u+1), fun σ hs => ?_⟩
            rw [if_neg hn]
            refine ⟨u, htu, ?_, (hs u (by omega)).symm ▸ hit, hN σ (fun i hi => hs i (by omega))⟩
            intro v hv hvu
            rw [hs v (by omega)]
            exact avoid v hv hvu
    have uniform_refinement (x : ℕ → S × A) (T : ℕ)
        (hx : ∀ τ ∈ PiNat.cylinder x T, compSat (φ₁ ++ φ₂) τ) :
        ∃ N, ∀ τ ∈ PiNat.cylinder x T,
          (∀ σ ∈ PiNat.cylinder τ N, compSat φ₁ σ) ∨
          (∀ σ ∈ PiNat.cylinder τ N, compSat φ₂ σ) := by
      letI : TopologicalSpace (S × A) := ⊥
      letI : DiscreteTopology (S × A) := discreteTopology_bot _
      let K := PiNat.cylinder x T
      have compact : IsCompact K := by
        apply IsClosed.isCompact
        change IsClosed (PiNat.cylinder x T)
        rw [PiNat.cylinder_eq_pi]
        exact isClosed_set_pi (fun _ _ => isClosed_singleton)
      have branch (ψ : CompGoal S A) (τ : ℕ → S × A) (hτ : compSat ψ τ) :
          ∃ N, ∀ σ ∈ PiNat.cylinder τ N, compSat ψ σ := by
        obtain ⟨q,hq,ht⟩ := hτ
        obtain ⟨N,hN⟩ := witness τ q 0 ht
        exact ⟨N, fun σ hσ => ⟨q,hq,hN σ hσ⟩⟩
      have localN (y : K) : ∃ N,
          (∀ σ ∈ PiNat.cylinder y.val N, compSat φ₁ σ) ∨
          (∀ σ ∈ PiNat.cylinder y.val N, compSat φ₂ σ) := by
        rcases (hsat _).mp (hx _ y.prop) with h₁ | h₂
        · obtain ⟨N,hN⟩ := branch _ _ h₁
          exact ⟨N, Or.inl hN⟩
        · obtain ⟨N,hN⟩ := branch _ _ h₂
          exact ⟨N, Or.inr hN⟩
      choose radius side using localN
      let U (y : K) := PiNat.cylinder y.val (radius y)
      obtain ⟨F,hF⟩ := compact.elim_finite_subcover U
        (fun y => PiNat.isOpen_cylinder (fun _ => S × A) _ _)
        (fun y hy => Set.mem_iUnion.mpr ⟨⟨y,hy⟩, PiNat.self_mem_cylinder _ _⟩)
      refine ⟨F.sup radius, fun τ hτ => ?_⟩
      obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (hF hτ)
      obtain ⟨hyF,hyτ⟩ := Set.mem_iUnion.mp hy
      have inclusion : PiNat.cylinder τ (F.sup radius) ⊆ U y := by
        intro σ hσ i hi
        exact (hσ i (hi.trans_le (Finset.le_sup hyF))).trans (hyτ i hi)
      exact (side y).imp (fun h σ hσ => h σ (inclusion hσ)) (fun h σ hσ => h σ (inclusion hσ))
    have lower (π : StochPolicy S A) (s : S) (T : ℕ) :
        probUpTo M π φ₁ s T + probUpTo M π φ₂ s T ≤ probUpTo M π (φ₁ ++ φ₂) s T := by
      unfold probUpTo
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro u _
      have hn := pos π s u
      have hd := disjoint u (s, a)
      have hu : Decides φ₁ (List.ofFn u) ∨ Decides φ₂ (List.ofFn u) →
          Decides (φ₁ ++ φ₂) (List.ofFn u) := by
        intro hg τ ht
        exact (hsat τ).2 (hg.imp (fun h => h τ ht) (fun h => h τ ht))
      by_cases h₁ : Decides φ₁ (List.ofFn u)
      · simp only [if_pos h₁, if_neg (hd h₁), if_pos (hu (Or.inl h₁)), add_zero, le_refl]
      · by_cases h₂ : Decides φ₂ (List.ofFn u)
        · simp only [if_neg h₁, if_pos h₂, if_pos (hu (Or.inr h₂)), zero_add, le_refl]
        · simp only [if_neg h₁, if_neg h₂, add_zero]
          split <;> first | exact hn | exact le_rfl
    let I (ψ : CompGoal S A) {n : ℕ} (v : Fin n → S × A) : ℝ :=
      if Decides ψ (List.ofFn v) then 1 else 0
    have asE (π : StochPolicy S A) (s : S) (ψ : CompGoal S A) (n : ℕ) :
        probUpTo M π ψ s n = E π s (@I ψ n) := by
      simp [E, I, probUpTo, ite_mul]
    have bound (π : StochPolicy S A) (s : S) (ψ : CompGoal S A) (n : ℕ) :
        probUpTo M π ψ s n ≤ 1 := by
      have heq := liftE π s (Nat.zero_le n) (fun _ => (1 : ℝ))
      rw [asE]
      calc
        _ ≤ E π s (fun _ : Fin n → S × A => (1 : ℝ)) := by
          apply compareE π s (le_refl n)
          intro v
          unfold I
          split <;> norm_num
        _ = _ := heq.trans (by simp [E, prefixProb])
    have dec (ψ : CompGoal S A) {n : ℕ} (v : Fin n → S × A) :
        Decides ψ (List.ofFn v) ↔ ∀ τ, (∀ i : Fin n, τ i = v i) → compSat ψ τ := by
      unfold Decides
      constructor
      · intro h τ ht
        apply h τ
        intro i hi
        simpa using ht ⟨i,by simpa using hi⟩
      · intro h τ ht
        apply h τ
        intro i
        simpa using ht i (by simpa using i.isLt)
    have mono (π : StochPolicy S A) (s : S) (ψ : CompGoal S A) :
        Monotone (probUpTo M π ψ s) := by
      intro n m hm
      rw [asE, asE]
      apply compareE π s hm
      intro v
      have hd : Decides ψ (List.ofFn (cut hm v)) → Decides ψ (List.ofFn v) := by
        rw [dec, dec]
        exact fun h τ ht => h τ (fun i => ht (Fin.castLE hm i))
      by_cases hh : Decides ψ (List.ofFn (cut hm v))
      · simp [I, hh, hd hh]
      · simp only [I, if_neg hh]
        split <;> norm_num
    have below (π : StochPolicy S A) (s : S) (ψ : CompGoal S A) (n : ℕ) :
        probUpTo M π ψ s n ≤ goalProb M π ψ s :=
      le_ciSup (show BddAbove _ from ⟨1, Set.forall_mem_range.mpr (bound π s ψ)⟩) n
    have add (π : StochPolicy S A) (s : S) :
        goalProb M π (φ₁ ++ φ₂) s = goalProb M π φ₁ s + goalProb M π φ₂ s := by
      apply le_antisymm
      · apply ciSup_le
        intro n
        let rep (u : Fin n → S × A) (i : ℕ) :=
          if hi : i < n then u ⟨i,hi⟩ else (s,a)
        have localBound (u : Fin n → S × A) : ∃ N, Decides (φ₁ ++ φ₂) (List.ofFn u) →
            ∀ τ ∈ PiNat.cylinder (rep u) n,
              (∀ σ ∈ PiNat.cylinder τ N, compSat φ₁ σ) ∨
              (∀ σ ∈ PiNat.cylinder τ N, compSat φ₂ σ) := by
          by_cases hd : Decides (φ₁ ++ φ₂) (List.ofFn u)
          · obtain ⟨N,hN⟩ := uniform_refinement (rep u) n (by
              intro τ ht
              apply (dec _ _).mp hd τ
              intro i
              simpa [rep, i.isLt] using ht i i.isLt)
            exact ⟨N,fun _ => hN⟩
          · exact ⟨0,fun hh => (hd hh).elim⟩
        choose N hN using localBound
        let m := max n (Finset.univ.sup N)
        have hm : n ≤ m := le_max_left ..
        have side (v : Fin m → S × A) (hd : Decides (φ₁ ++ φ₂) (List.ofFn (cut hm v))) :
            Decides φ₁ (List.ofFn v) ∨ Decides φ₂ (List.ofFn v) := by
          let τ (i : ℕ) := if hi : i < m then v ⟨i,hi⟩ else (s,a)
          let u := cut hm v
          have ht : τ ∈ PiNat.cylinder (rep u) n := by
            intro i hi
            simp [τ,rep,hi,hi.trans_le hm,u,cut]
          have hNm : N u ≤ m := (Finset.le_sup (f := N) (Finset.mem_univ u)).trans (le_max_right ..)
          have toD (ψ : CompGoal S A) (hh : ∀ σ ∈ PiNat.cylinder τ (N u), compSat ψ σ) :
              Decides ψ (List.ofFn v) := by
            apply (dec _ _).mpr
            intro σ hσ
            apply hh
            intro i hi
            simpa [τ, hi.trans_le hNm] using hσ ⟨i,hi.trans_le hNm⟩
          exact (hN u hd τ ht).imp (toD _) (toD _)
        calc
          _ ≤ E π s (fun v : Fin m → S × A => I φ₁ v + I φ₂ v) := by
            rw [asE]
            apply compareE π s hm
            intro v
            have hside := side v
            unfold I
            clear * - hside
            split_ifs <;> norm_num <;> tauto
          _ = probUpTo M π φ₁ s m + probUpTo M π φ₂ s m := by
            simp only [asE, E, add_mul, Finset.sum_add_distrib]
          _ ≤ _ := add_le_add (below π s φ₁ m) (below π s φ₂ m)
      · apply le_of_sub_nonneg
        suffices h₁ : goalProb M π φ₁ s ≤ goalProb M π (φ₁ ++ φ₂) s - goalProb M π φ₂ s by linarith only [h₁]
        apply ciSup_le
        intro n
        suffices h₂ : goalProb M π φ₂ s ≤ goalProb M π (φ₁ ++ φ₂) s - probUpTo M π φ₁ s n by linarith only [h₂]
        apply ciSup_le
        intro m
        have hnm := add_le_add (mono π s φ₁ (le_max_left n m)) (mono π s φ₂ (le_max_right n m))
        linarith only [hnm,lower π s (max n m), below π s (φ₁ ++ φ₂) (max n m)]
    exact add π s₀
  let word (w : Fin n → Bool) := trialSeq b s a s' (List.ofFn w)
  have addWords (π : StochPolicy S A) (L : List (Fin n → Bool)) (hL : L.Nodup) :
      goalProb M π (L.map word) s₀ = (L.map (fun w => goalProb M π [word w] s₀)).sum := by
    clear * - s₀ s s' a b n uniq additive word π L hL
    induction L with
    | nil =>
      have empty (T : ℕ) (u : Fin T → S × A) : ¬ Decides [] (List.ofFn u) := by
        intro h
        let τ (i : ℕ) := if hi : i < T then u ⟨i,hi⟩ else (s₀,b)
        have ht := h τ (by intro i hi; simp [τ, show i < T by simpa using hi])
        simpa [compSat] using ht
      simp [goalProb,probUpTo,empty]
    | cons w L ih =>
      have inc : IsIncompatible [word w] (L.map word) := by
        intro τ h₁ h₂
        obtain ⟨q,hq,h₂⟩ := h₂
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
        have extract (u : Fin n → Bool) (hu : seqSat τ (word u) 0) :
            seqSat τ (visitSeq s a s' (List.ofFn u)) 0 := hu.2
        have hw : seqSat τ (word w) 0 := by simpa [compSat] using h₁
        have same := uniq τ 0 _ _ (by simp) (extract _ hw) (extract _ h₂)
        exact (List.nodup_cons.mp hL).1 ((List.ofFn_injective same) ▸ hv)
      simpa [ih (List.nodup_cons.mp hL).2] using additive [word w] (L.map word) inc π
  let words (r : ℕ) := Finset.univ.filter (fun w : Fin n → Bool => onesCount w = r)
  have count (r : ℕ) : (words r).card = n.choose r := by
    clear * - n words r
    let support (w : Fin n → Bool) := Finset.univ.filter (fun i => w i = true)
    have hcard : (words r).card = ((Finset.univ : Finset (Fin n)).powersetCard r).card := by
      apply Finset.card_bij (fun w _ => support w)
      · intro w hw
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hw).2⟩
      · intro v hv w hw heq
        funext i
        have hh : i ∈ support v ↔ i ∈ support w := heq ▸ Iff.rfl
        simpa [support] using hh
      · intro u hu
        let w (i : Fin n) := decide (i ∈ u)
        have hs : support w = u := by ext i; simp [support,w]
        refine ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,hs⟩
        exact (congrArg Finset.card hs).trans (Finset.mem_powersetCard.mp hu).2
    simpa using hcard
  let val (r : ℕ) := M.P s a s' ^ r * (1 - M.P s a s') ^ (n-r)
  suffices H : (∀ w, goalProb M πstar [word w] s₀ = val (onesCount w)) ∧
      (∀ (π : StochPolicy S A) w, goalProb M π [word w] s₀ ≤ val (onesCount w)) by
    refine ⟨additive, πstar, ?_⟩
    intro R
    let W := Finset.univ.filter (fun w : Fin n → Bool => R (onesCount w))
    let T := (Finset.range (n+1)).filter R
    have sumEq (π : StochPolicy S A) : goalProb M π (binGoal b s a s' n R) s₀ =
        ∑ w ∈ W, goalProb M π [word w] s₀ := by
      have hg : binGoal b s a s' n R = W.toList.map word := by
        unfold binGoal W word onesCount
        congr 3
      rw [hg]
      simpa using addWords π W.toList (Finset.nodup_toList _)
    have maps (w) (hw : w ∈ W) : onesCount w ∈ T := by
      have h : onesCount w ≤ n := by
        simpa [onesCount] using (Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => w i = true))
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (Finset.mem_filter.mp hw).2⟩
    have total : (∑ w ∈ W, val (onesCount w)) = ∑ r ∈ T, binPmf n (M.P s a s') r := by
      rw [← Finset.sum_fiberwise_of_maps_to' maps val]
      apply Finset.sum_congr rfl
      intro r hr
      have he : W.filter (fun w => onesCount w = r) = words r := by
        ext w
        simp only [W, words, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨And.right, fun h => ⟨h ▸ (Finset.mem_filter.mp hr).2, h⟩⟩
      rw [he]
      simp [val, count, binPmf, mul_assoc]
    have eqv := sumEq πstar
    simp_rw [H.1] at eqv
    exact ⟨eqv.trans total, fun π => (sumEq π).le.trans
      ((Finset.sum_le_sum fun w _ => H.2 π w).trans total.le)⟩
  let shift (π : StochPolicy S A) (z : S × A) : StochPolicy S A :=
    ⟨fun h x c => π.act (z :: h) x c, fun _ _ _ => π.nonneg .., fun _ _ => π.sum_one ..⟩
  have headFactor (π : StochPolicy S A) (x : S) (c : A) {t : ℕ}
      (v : Fin (t+1) → S × A) :
      prefixProb M π x (Fin.cons (x,c) v) =
        π.act [] x c * M.P x c (v 0).1 * prefixProb M (shift π (x,c)) (v 0).1 v := by
    clear * - π x c t v
    let u : Fin (t+2) → S × A := Fin.cons (x,c) v
    have hist (i : Fin (t+1)) : histBefore u i.succ = (x,c) :: histBefore v i := by
      unfold histBefore
      rw [List.ofFn_succ]
      congr 1
    unfold prefixProb
    rw [if_pos (by intro h; rfl), one_mul, Fin.prod_univ_succ]
    rw [if_pos (by intro h; rfl), one_mul]
    have h0 : histBefore u 0 = [] := rfl
    change (π.act (histBefore u 0) (u 0).1 (u 0).2 * _) * _ = _
    rw [h0]
    simp only [u, Fin.cons_zero, Fin.val_zero, Nat.zero_add, Nat.lt_add_one_iff,
      show 1 ≤ t+1 by omega, dite_true, Nat.zero_lt_succ, forall_const, ite_true, one_mul]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    change π.act (histBefore u i.succ) _ _ * _ = _
    rw [hist]
    congr 1
    split <;> rename_i h
    · rw [dif_pos (by simp only [Fin.val_succ] at h ⊢; omega)]
      rfl
    · rw [dif_neg (by simp only [Fin.val_succ] at h ⊢; omega)]
  have parseAt (τ : ℕ → S × A) (t : ℕ) (e : Bool) (l : List Bool) :
      seqSat τ (visitSeq s a s' (e :: l)) t ↔
        ∃ u, t ≤ u ∧ (∀ j, t ≤ j → j < u → τ j ≠ (s,a)) ∧
          τ u = (s,a) ∧
          (τ (u+1)).1 ∈ (if e then ({s'} : Set S) else {s'}ᶜ) ∧
          seqSat τ (visitSeq s a s' l) (u+1) := by
    simp [visitSeq, seqSat, evVisit, nextIn, opNext, opEventually, opNow]
  have reindex (τ : ℕ → S × A) (w : List Bool) (t : ℕ) :
      seqSat (fun j => τ (j+1)) (visitSeq s a s' w) t ↔
      seqSat τ (visitSeq s a s' w) (t+1) := by
    clear * - parseAt τ w t
    induction w generalizing t with
    | nil => simp [visitSeq,seqSat]
    | cons e l ih =>
      rw [parseAt, parseAt]
      constructor
      · rintro ⟨u,ht,ha,hu,hb,hl⟩
        refine ⟨u+1,by omega,?_,hu,hb,(ih _).mp hl⟩
        rintro (_ | j) hj hju
        · omega
        · exact ha j (by omega) (by omega)
      · rintro ⟨(_ | u),ht,ha,hu,hb,hl⟩
        · omega
        · exact ⟨u,by omega,fun j hj hju => ha (j+1) (by omega) (by omega),hu,hb,(ih _).mpr hl⟩
  have firstStep (τ : ℕ → S × A) (e : Bool) (l : List Bool) :
      seqSat τ (visitSeq s a s' (e :: l)) 0 ↔
      if τ 0 = (s,a) then
        (τ 1).1 ∈ (if e then ({s'} : Set S) else {s'}ᶜ) ∧
        seqSat (fun j => τ (j+1)) (visitSeq s a s' l) 0
      else seqSat (fun j => τ (j+1)) (visitSeq s a s' (e :: l)) 0 := by
    clear * - s a parseAt reindex τ e l
    rw [reindex, reindex, parseAt]
    by_cases h : τ 0 = (s,a) <;> simp only [h, if_true, if_false] 
    · constructor
      · rintro ⟨u,_,ha,_,hb,hl⟩
        have hu : u = 0 := by by_contra! hn; exact ha 0 (by omega) (by omega) h
        subst u
        exact ⟨hb,hl⟩
      · rintro ⟨hb,hl⟩
        exact ⟨0,by omega,by omega,h,hb,hl⟩
    · rw [parseAt]
      constructor
      · rintro ⟨u,_,ha,hu,hb,hl⟩
        refine ⟨u,?_,fun j _ hj => ha j (by omega) hj,hu,hb,hl⟩
        by_contra! hh
        exact h ((show u = 0 by omega) ▸ hu)
      · rintro ⟨u,_,ha,hu,hb,hl⟩
        refine ⟨u,by omega,?_,hu,hb,hl⟩
        rintro (_ | j) _ hj
        · exact h
        · exact ha _ (by omega) hj
  let Test (B : (ℕ → S × A) → Prop) {t : ℕ} (v : Fin t → S × A) :=
    ∀ τ : ℕ → S × A, (∀ i : Fin t, τ i = v i) → B τ
  let prob (π : StochPolicy S A) (B : (ℕ → S × A) → Prop) (x : S) (t : ℕ) :=
    ∑ v : Fin t → S × A, if Test B v then prefixProb M π x v else 0
  let prepend (z : S × A) (τ : ℕ → S × A) : ℕ → S × A := fun i => match i with | 0 => z | j+1 => τ j
  have preTest (B : (ℕ → S × A) → Prop) (z : S × A) {t : ℕ} (v : Fin t → S × A) :
      Test B (Fin.cons z v) ↔ Test (fun τ => B (prepend z τ)) v := by
    clear * - prepend B z t v
    constructor
    · intro h τ ht
      apply h (prepend z τ)
      exact Fin.cases (by rfl) (fun i => (ht i).trans (Fin.cons_succ (α := fun _ : Fin (t+1) => S × A) z v i).symm)
    · intro h τ ht
      have he : prepend z (fun i => τ (i+1)) = τ := by
        funext i
        cases i with
        | zero => exact (ht 0).symm
        | succ i => rfl
      rw [← he]
      exact h (fun j => τ (j+1)) (fun i => (ht i.succ).trans (Fin.cons_succ ..))
  have wrong (π : StochPolicy S A) (x : S) {t : ℕ} (v : Fin (t+1) → S × A) (h : (v 0).1 ≠ x) :
      prefixProb M π x v = 0 := by
    unfold prefixProb
    rw [if_neg (fun hh => h (hh (by omega))), zero_mul]
  have probStep (π : StochPolicy S A) (B : (ℕ → S × A) → Prop) (x : S) (t : ℕ) :
      prob π B x (t+2) = ∑ c, π.act [] x c * ∑ y, M.P x c y *
        prob (shift π (x,c)) (fun τ => B (prepend (x,c) τ)) y (t+1) := by
    clear * - M headFactor Test prob preTest wrong π B x t
    unfold prob
    rw [← (Fin.consEquiv (fun _ : Fin (t+2) => S × A)).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    change (∑ z : S, ∑ c : A, ∑ v : Fin (t+1) → S × A,
      if Test B (Fin.cons (z,c) v) then prefixProb M π x (Fin.cons (z,c) v) else 0) = _
    rw [Finset.sum_eq_single x]
    · apply Finset.sum_congr rfl
      intro c _
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_eq_single (v 0).1, preTest, headFactor]
      · split <;> simp [mul_assoc]
      · intro y _ hy
        simp [wrong _ y v (Ne.symm hy)]
      · simp
    · intro z _ hz
      apply Finset.sum_eq_zero
      intro c _
      apply Finset.sum_eq_zero
      intro v _
      simp [wrong _ x (Fin.cons (z,c) v) (by simpa using hz)]
    · simp
  let Pinf (π : StochPolicy S A) (B : (ℕ → S × A) → Prop) (x : S) := ⨆ t, prob π B x t
  let flag (B : (ℕ → S × A) → Prop) {t : ℕ} (v : Fin t → S × A) : ℝ := if Test B v then 1 else 0
  have probE (π : StochPolicy S A) (B : (ℕ → S × A) → Prop) (x : S) (t : ℕ) :
      prob π B x t = E π x (@flag B t) := by simp [prob,E,flag,ite_mul]
  have totalE (π : StochPolicy S A) (x : S) (t : ℕ) : E π x (fun _ : Fin t → S × A => (1 : ℝ)) = 1 := by
    have heq := liftE π x (Nat.zero_le t) (fun _ => (1 : ℝ))
    exact heq.trans (by simp [E,prefixProb])
  have probBound (π : StochPolicy S A) (B : (ℕ → S × A) → Prop) (x : S) (t : ℕ) :
      prob π B x t ≤ 1 := by
    rw [probE, ← totalE π x t]
    apply compareE π x (le_refl t)
    intro v
    unfold flag
    split <;> norm_num
  have probMono (π : StochPolicy S A) (B : (ℕ → S × A) → Prop) (x : S) : Monotone (prob π B x) := by
    clear * - cut compareE Test flag probE π B x
    intro t m hm
    rw [probE,probE]
    apply compareE π x hm
    intro v
    have ext : Test B (cut hm v) → Test B v :=
      fun h τ ht => h τ (fun i => ht (Fin.castLE hm i))
    unfold flag
    clear * - ext
    split_ifs <;> norm_num <;> tauto
  have probConv (π : StochPolicy S A) (B : (ℕ → S × A) → Prop) (x : S) :
      Filter.Tendsto (prob π B x) Filter.atTop (nhds (Pinf π B x)) :=
    tendsto_atTop_ciSup (probMono π B x) ⟨1,Set.forall_mem_range.mpr (probBound π B x)⟩
  have Pstep (π : StochPolicy S A) (B : (ℕ → S × A) → Prop) (x : S) :
      Pinf π B x = ∑ c, π.act [] x c * ∑ y, M.P x c y *
        Pinf (shift π (x,c)) (fun τ => B (prepend (x,c) τ)) y := by
    clear * - prob probStep probConv π B x
    have h := (probConv π B x).comp (Filter.tendsto_add_atTop_nat 2)
    change Filter.Tendsto (fun t => prob π B x (t+2)) _ _ at h
    simp_rw [probStep] at h
    apply tendsto_nhds_unique h
    apply tendsto_finsetSum
    intro c _
    apply Filter.Tendsto.const_mul
    apply tendsto_finsetSum
    intro y _
    exact ((probConv _ _ _).comp (Filter.tendsto_add_atTop_nat 1)).const_mul _
  have bridge (π : StochPolicy S A) (g : CompGoal S A) (x : S) :
      goalProb M π g x = Pinf π (compSat g) x := by
    clear * - Test prob Pinf π g x
    unfold goalProb Pinf
    congr 1
    funext t
    unfold probUpTo prob
    apply Finset.sum_congr rfl
    intro v _
    have hh : Decides g (List.ofFn v) ↔ Test (compSat g) v := by
      constructor
      · intro h τ ht
        apply h τ
        intro i hi
        simpa using ht ⟨i,by simpa using hi⟩
      · intro h τ ht
        exact h τ (fun i => by simpa using ht i (by simpa using i.isLt))
    simp only [hh]
  let Sat (w : List Bool) (τ : ℕ → S × A) := seqSat τ (visitSeq s a s' w) 0
  let ok (e : Bool) (y : S) := y ∈ (if e then ({s'} : Set S) else {s'}ᶜ)
  let q (e : Bool) := if e then M.P s a s' else 1 - M.P s a s'
  let weight (w : List Bool) := (w.map q).prod
  have rowBit (e : Bool) : (∑ y : S, if ok e y then M.P s a y else 0) = q e := by
    clear * - M s s' a ok q e
    cases e
    · have hh : (∑ y : S, if ok false y then M.P s a y else 0) +
            (∑ y : S, if y = s' then M.P s a y else 0) = 1 := by
          rw [← Finset.sum_add_distrib, ← M.sum_one s a]
          apply Finset.sum_congr rfl
          intro y _
          by_cases h : y = s' <;> simp [ok,h]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at hh
      change _ = 1 - M.P s a s'
      linarith only [hh]
    · simp [ok,q]
  have qpos (e : Bool) : 0 ≤ q e := by
    rw [← rowBit]
    exact Finset.sum_nonneg fun i _ => by split <;> first | exact M.nonneg .. | exact le_rfl
  have wpos (w : List Bool) : 0 ≤ weight w := by
    apply List.prod_nonneg
    intro z hz
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hz
    exact qpos e
  have full (w : List Bool) (all : ∀ e ∈ w, ∀ y, ok e y) : weight w = 1 := by
    induction w with
    | nil => rfl
    | cons e w ih =>
      have hh : q e = 1 := by simpa [← rowBit, all e (by simp)] using M.sum_one s a
      simpa [weight,hh] using ih (fun c hc => all c (by simp [hc]))
  have oneBound (π : StochPolicy S A) (x : S) (w : List Bool) :
      prob π (Sat w) x 1 ≤ weight w := by
    clear * - s s' a parseAt Test prob prepend probBound Sat ok weight wpos full π x w
    by_cases hw : weight w = 1
    · rw [hw]
      exact probBound .. 
    · have no (v : Fin 1 → S × A) : ¬ Test (Sat w) v := by
        intro hv
        apply hw
        apply full
        intro e he y
        let τ := prepend (v 0) (fun _ => (y,a))
        have sat : Sat w τ := hv τ (fun i => by fin_cases i; rfl)
        have aux (l : List Bool) (t : ℕ) (h : seqSat τ (visitSeq s a s' l) t) :
            ∀ c ∈ l, ok c y := by
          induction l generalizing t with
          | nil => simp
          | cons c l ih =>
            obtain ⟨u,_,_,_,hb,hl⟩ := (parseAt ..).mp h
            exact List.forall_mem_cons.mpr ⟨hb,ih _ hl⟩
        exact aux w 0 sat e he
      simpa [prob,no] using wpos w
  have probAt (π : StochPolicy S A) (B C : (ℕ → S × A) → Prop) (x : S)
      (h : ∀ τ : ℕ → S × A, (τ 0).1 = x → (B τ ↔ C τ)) (t : ℕ) :
      prob π B x (t+1) = prob π C x (t+1) := by
    clear * - Test prob wrong π B C x h t
    unfold prob
    apply Finset.sum_congr rfl
    intro v _
    by_cases hx : (v 0).1 = x
    · have htest : Test B v ↔ Test C v := by
        constructor <;> intro hv τ ht
        · exact (h τ ((congrArg Prod.fst (ht 0)).trans hx)).mp (hv τ ht)
        · exact (h τ ((congrArg Prod.fst (ht 0)).trans hx)).mpr (hv τ ht)
      simp only [htest]
    · simp [wrong π x v hx]
  have nilProb (π : StochPolicy S A) (x : S) (t : ℕ) : prob π (Sat []) x t = 1 := by
    rw [probE, ← totalE π x t]
    congr 1
    funext v
    exact if_pos (fun _ _ => trivial)
  have noProb (π : StochPolicy S A) (x : S) (t : ℕ) :
      prob π (fun _ => False) x t = 0 := by
    have no (v : Fin t → S × A) : ¬ Test (fun _ => False) v := by
      intro h
      exact h (fun i => if hi : i < t then v ⟨i,hi⟩ else (x,a)) (by intro i; simp [i.isLt])
    simp [prob,no]
  have oneAction (π : StochPolicy S A) (z : S × A) (y : S) (e : Bool) (l : List Bool) (t : ℕ) :
      prob π (fun τ => Sat (e::l) (prepend z τ)) y (t+1) =
      if z = (s,a) then (if ok e y then prob π (Sat l) y (t+1) else 0)
      else prob π (Sat (e::l)) y (t+1) := by
    clear * - s a firstStep prepend Sat ok probAt noProb π z y e l t
    have deriv (τ : ℕ → S × A) : Sat (e::l) (prepend z τ) ↔
        if z = (s,a) then ok e (τ 0).1 ∧ Sat l τ else Sat (e::l) τ := firstStep .. 
    by_cases hz : z = (s,a)
    · rw [if_pos hz]
      by_cases he : ok e y
      · rw [if_pos he]
        exact probAt _ _ _ _ (fun τ ht => by simp only [deriv,if_pos hz,ht,he,true_and]) _
      · rw [if_neg he, ← noProb π y (t+1)]
        exact probAt _ _ _ _ (fun τ ht => by simp only [deriv,if_pos hz,ht,he,false_and]) _
    · rw [if_neg hz]
      exact probAt _ _ _ _ (fun τ _ => by rw [deriv,if_neg hz]) _
  have sumBit (e : Bool) (k : ℝ) :
      (∑ y, M.P s a y * (if ok e y then k else 0)) = q e * k := by
    rw [← rowBit, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : ok e y <;> simp [h]
  have upper (t : ℕ) (π : StochPolicy S A) (x : S) (w : List Bool) :
      prob π (Sat w) x (t+1) ≤ weight w := by
    clear * - M s a probStep q weight oneBound nilProb oneAction sumBit t π x w
    induction t generalizing π x w with
    | zero => exact oneBound ..
    | succ t ih =>
      cases w with
      | nil => rw [nilProb]; exact le_rfl
      | cons e l =>
        rw [probStep]
        calc
          _ ≤ ∑ c, π.act [] x c * weight (e::l) := by
            apply Finset.sum_le_sum
            intro c _
            apply mul_le_mul_of_nonneg_left _ (π.nonneg ..)
            simp_rw [oneAction]
            by_cases h : (x,c) = (s,a)
            · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
              simp only [if_true]
              rw [show weight (e::l) = q e * weight l from rfl, ← sumBit]
              apply Finset.sum_le_sum
              intro y _
              apply mul_le_mul_of_nonneg_left _ (M.nonneg ..)
              split <;> first | exact ih .. | exact le_rfl
            · simp only [if_neg h]
              calc
                _ ≤ ∑ y, M.P x c y * weight (e::l) := Finset.sum_le_sum fun y _ =>
                  mul_le_mul_of_nonneg_left (ih ..) (M.nonneg ..)
                _ = _ := by rw [← Finset.sum_mul,M.sum_one,one_mul]
          _ = _ := by rw [← Finset.sum_mul,π.sum_one,one_mul]
  have upInf (π : StochPolicy S A) (x : S) (w : List Bool) : Pinf π (Sat w) x ≤ weight w :=
    le_of_tendsto ((probConv π (Sat w) x).comp (Filter.tendsto_add_atTop_nat 1))
      (Filter.Eventually.of_forall fun t => upper t π x w)
  have jump (π : StochPolicy S A) (z : S × A) (y : S) (e : Bool) (l : List Bool) :
      Pinf π (fun τ => Sat (e::l) (prepend z τ)) y =
      if z = (s,a) then (if ok e y then Pinf π (Sat l) y else 0)
      else Pinf π (Sat (e::l)) y := by
    have h := (probConv π (fun τ => Sat (e::l) (prepend z τ)) y).comp (Filter.tendsto_add_atTop_nat 1)
    change Filter.Tendsto (fun t => prob π _ y (t+1)) _ _ at h
    simp_rw [oneAction] at h
    split_ifs at h ⊢ <;> apply tendsto_nhds_unique h <;>
      first | exact (probConv _ _ _).comp (Filter.tendsto_add_atTop_nat 1) | exact tendsto_const_nhds
  let U : StochPolicy S A := ⟨fun _ _ _ => 1 / Fintype.card A, by intros; positivity,
    by intros; simp [Fintype.card_ne_zero]⟩
  have nilInf (π : StochPolicy S A) (x : S) : Pinf π (Sat []) x = 1 := by
    simp [Pinf,nilProb]
  have uniformVal (w : List Bool) (x : S) : Pinf U (Sat w) x = weight w := by
    clear * - M s a K Kfixed prepend Pinf Pstep Sat ok weight sumBit upInf jump U nilInf w x
    induction w generalizing x with
    | nil => exact nilInf .. 
    | cons e l ih =>
      let V (x : S) := Pinf U (Sat (e::l)) x
      let k := weight (e::l)
      have bell (x : S) : V x = (∑ c : A, ∑ y, M.P x c y *
          (if (x,c) = (s,a) then (if ok e y then weight l else 0) else V y)) / Fintype.card A := by
        rw [show V x = _ from Pstep U (Sat (e::l)) x]
        change (∑ c, (1 / (Fintype.card A : ℝ)) * ∑ y, M.P x c y *
            Pinf U (fun τ => Sat (e::l) (prepend (x,c) τ)) y) = _
        simp_rw [jump,ih]
        rw [← Finset.mul_sum]
        ring
      have hd := Kfixed (fun y => k - V y) (fun y => sub_nonneg.mpr (upInf U y _)) (by
        intro z
        rw [bell z]
        unfold K
        rw [eq_sub_iff_add_eq, ← add_div, ← Finset.sum_add_distrib]
        have row (c : A) : (∑ y, M.P z c y * (if (z,c) = (s,a) then 0 else k - V y)) +
            (∑ y, M.P z c y * (if (z,c) = (s,a) then (if ok e y then weight l else 0) else V y)) = k := by
          by_cases h : (z,c) = (s,a)
          · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
            simp only [if_true,mul_zero,Finset.sum_const_zero,zero_add]
            exact sumBit .. 
          · simp only [if_neg h]
            rw [← Finset.sum_add_distrib]
            simp_rw [← mul_add, sub_add_cancel]
            rw [← Finset.sum_mul,M.sum_one,one_mul]
        simp_rw [row]
        simp [Fintype.card_ne_zero])
      exact (sub_eq_zero.mp (hd x)).symm
  have weightW (w : Fin n → Bool) : weight (List.ofFn w) = val (onesCount w) := by
    have card := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun i => w i = true)
    simp only [Finset.card_univ,Fintype.card_fin] at card
    unfold weight q val onesCount
    rw [List.map_ofFn,List.prod_ofFn]
    simp only [Function.comp_apply,Finset.prod_ite,Finset.prod_const]
    congr 2
    omega
  have start (w : Fin n → Bool) (τ : ℕ → S × A) :
      compSat [word w] τ ↔ (τ 0).2 = b ∧ Sat (List.ofFn w) τ := by
    simp only [compSat,List.mem_singleton,exists_eq_left]
    exact Iff.rfl
  have shifted (z : S × A) : shift πstar z = U := by
    unfold shift πstar U
    congr 1
  constructor
  · intro w
    rw [bridge,Pstep]
    change (∑ c, (if c = b then (1:ℝ) else 0) * _) = _
    rw [Finset.sum_eq_single b]
    · simp only [if_true,one_mul,shifted,← weightW]
      have eqB : (fun τ => compSat [word w] (prepend (s₀,b) τ)) =
          (fun τ => Sat (List.ofFn w) (prepend (s₀,b) τ)) := by
        funext τ
        exact propext ((start ..).trans (and_iff_right rfl))
      rw [eqB]
      generalize List.ofFn w = l
      cases l with
      | nil =>
        have hh : (fun τ => Sat [] (prepend (s₀,b) τ)) = Sat [] := rfl
        simp_rw [hh,nilInf,mul_one]
        exact M.sum_one ..
      | cons e l =>
        simp_rw [jump,uniformVal]
        by_cases h : (s₀,b) = (s,a)
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
          simp only [if_true]
          exact sumBit ..
        · simp only [if_neg h, ← Finset.sum_mul, M.sum_one,one_mul]
    · intro c _ hc
      simp [hc]
    · simp
  · intro π w
    rw [bridge, ← weightW]
    apply le_trans _ (upInf π s₀ (List.ofFn w))
    apply ciSup_le
    intro t
    apply le_trans _ (le_ciSup (show BddAbove _ from ⟨1,Set.forall_mem_range.mpr (probBound π (Sat (List.ofFn w)) s₀)⟩) t)
    rw [probE,probE]
    apply compareE π s₀ (le_refl t)
    intro v
    have himp : Test (compSat [word w]) (cut (le_refl t) v) → Test (Sat (List.ofFn w)) v :=
      fun h τ ht => ((start w τ).mp (h τ ht)).2
    unfold flag
    clear * - himp
    split_ifs <;> norm_num <;> tauto

end GeneralAgentsPO
