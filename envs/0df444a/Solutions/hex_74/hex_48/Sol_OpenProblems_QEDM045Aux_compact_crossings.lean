-- Prove2me | solution 1 for OpenProblems.QEDM045Aux.compact_crossings
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T17:24:29.164534+00:00
-- url     : https://prove2.me/submissions/01087160-f681-4513-a649-79280273a7a5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045
import Theorems.hex_a6.hex_b9.Thm_OpenProblems_QEDM045Aux_rectangle_chains
set_option autoImplicit false
open OpenProblems.QEDM045

private lemma abc_lipschitz : LipschitzWith 2 abc := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro v w
  have hcoord : ∀ j : Fin 3, |v j - w j| ≤ dist v w := by
    intro j
    simpa [Real.dist_eq] using dist_le_pi_dist v w j
  change dist (abc v) (abc w) ≤ (2 : ℝ) * dist v w
  rw [dist_pi_le_iff (by positivity : 0 ≤ (2 : ℝ) * dist v w)]
  intro i
  fin_cases i <;> simp [abc, Real.dist_eq]
  · have h1 := Real.abs_sin_sub_sin_le (v 2) (w 2)
    have h2 := Real.abs_cos_sub_cos_le (v 1) (w 1)
    have h1' : |v 2 - w 2| ≤ dist v w := hcoord 2
    have h2' : |v 1 - w 1| ≤ dist v w := hcoord 1
    have hsum := abs_add_le (Real.sin (v 2) - Real.sin (w 2))
      (Real.cos (v 1) - Real.cos (w 1))
    have heq : Real.sin (v 2) + Real.cos (v 1) - (Real.sin (w 2) + Real.cos (w 1))
        = (Real.sin (v 2) - Real.sin (w 2)) + (Real.cos (v 1) - Real.cos (w 1)) := by ring
    rw [heq]
    linarith
  · have h1 := Real.abs_sin_sub_sin_le (v 0) (w 0)
    have h2 := Real.abs_cos_sub_cos_le (v 2) (w 2)
    have h1' : |v 0 - w 0| ≤ dist v w := hcoord 0
    have h2' : |v 2 - w 2| ≤ dist v w := hcoord 2
    have hsum := abs_add_le (Real.sin (v 0) - Real.sin (w 0))
      (Real.cos (v 2) - Real.cos (w 2))
    have heq : Real.sin (v 0) + Real.cos (v 2) - (Real.sin (w 0) + Real.cos (w 2))
        = (Real.sin (v 0) - Real.sin (w 0)) + (Real.cos (v 2) - Real.cos (w 2)) := by ring
    rw [heq]
    linarith
  · have h1 := Real.abs_sin_sub_sin_le (v 1) (w 1)
    have h2 := Real.abs_cos_sub_cos_le (v 0) (w 0)
    have h1' : |v 1 - w 1| ≤ dist v w := hcoord 1
    have h2' : |v 0 - w 0| ≤ dist v w := hcoord 0
    have hsum := abs_add_le (Real.sin (v 1) - Real.sin (w 1))
      (Real.cos (v 0) - Real.cos (w 0))
    have heq : Real.sin (v 1) + Real.cos (v 0) - (Real.sin (w 1) + Real.cos (w 0))
        = (Real.sin (v 1) - Real.sin (w 1)) + (Real.cos (v 0) - Real.cos (w 0)) := by ring
    rw [heq]
    linarith

private lemma flow_add (Φ : ℝ → R3 → R3) (hΦ : IsABCFlow Φ) (t s : ℝ) (x : R3) :
    Φ (t + s) x = Φ s (Φ t x) := by
  let f : ℝ → R3 := fun u => Φ (t + u) x
  let g : ℝ → R3 := fun u => Φ u (Φ t x)
  have hf : ∀ u : ℝ, HasDerivAt f (abc (f u)) u ∧ f u ∈ (Set.univ : Set R3) := by
    intro u
    refine ⟨?_, trivial⟩
    have hder := (hΦ x).2 (t + u)
    have hcomp := hder.comp_const_add t u
    simpa [f] using hcomp
  have hg : ∀ u : ℝ, HasDerivAt g (abc (g u)) u ∧ g u ∈ (Set.univ : Set R3) := by
    intro u
    refine ⟨?_, trivial⟩
    simpa [g] using (hΦ (Φ t x)).2 u
  have hv : ∀ u : ℝ, LipschitzOnWith (2 : NNReal) (fun y => abc y) (Set.univ : Set R3) := by
    intro u
    exact abc_lipschitz.lipschitzOnWith
  have hfun : f = g :=
    ODE_solution_unique_univ (v := fun _ y => abc y) (s := fun _ => Set.univ)
      (K := 2) (f := f) (g := g) hv hf hg (t₀ := 0)
      (by simpa [f, g] using (hΦ (Φ t x)).1.symm)
  have := congrFun hfun s
  simpa [f, g] using this

private noncomputable def shift (m : Fin 3 → ℤ) : R3 := fun k => (m k : ℝ)*(2*Real.pi)

private lemma shiftFlow (Φ : ℝ → R3 → R3) (h : IsABCFlow Φ) (t : ℝ)
    (x : R3) (m : Fin 3 → ℤ) : Φ t (x + shift m) = Φ t x + shift m := by
  have periodic (v : R3) : abc (v + shift m) = abc v := by
    simp [abc,shift,Real.sin_add_int_mul_two_pi,Real.cos_add_int_mul_two_pi]
  have eq : (fun a => Φ a (x + shift m)) = fun a => Φ a x + shift m := by
    apply ODE_solution_unique_univ (v := fun _ => abc) (s := fun _ => Set.univ)
      (K := 2) (t₀ := 0) (fun _ => abc_lipschitz.lipschitzOnWith)
    · exact fun a => ⟨(h _).2 a,trivial⟩
    · intro a
      refine ⟨?_,trivial⟩
      rw [periodic]
      exact ((h x).2 a).add_const _
    · rw [(h _).1,(h x).1]
  exact congrFun eq t


private lemma cutArc (g : ℝ → ℝ) (a b : ℝ) (ab : a ≤ b)
    (cg : ContinuousOn g (Set.Icc a b)) (left : g a ≤ -1) (right : 1 ≤ g b) :
    ∃ l r, l ≤ r ∧ Set.Icc l r ⊆ Set.Icc a b ∧ g l = -1 ∧ g r = 1 ∧
      ∀ t ∈ Set.Icc l r, |g t| ≤ 1 := by
  have level (c : ℝ) : IsCompact (Set.Icc a b ∩ g ⁻¹' {c}) :=
    isCompact_Icc.inter_right (cg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      |>.of_isClosed_subset (cg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
        (fun x hx => ⟨hx.1,hx⟩)
  obtain ⟨v,hv,ev⟩ := intermediate_value_Icc ab cg (show (1:ℝ) ∈ Set.Icc (g a) (g b) from ⟨by linarith,right⟩)
  obtain ⟨r,hr,first⟩ := (level 1).exists_isLeast ⟨v,hv,ev⟩
  have er : g r = 1 := hr.2
  have ar := hr.1.1
  have rb := hr.1.2
  have ca := cg.mono (Set.Icc_subset_Icc le_rfl rb)
  obtain ⟨w,hw,ew⟩ := intermediate_value_Icc ar ca (show (-1:ℝ) ∈ Set.Icc (g a) (g r) from ⟨left,by linarith⟩)
  obtain ⟨l,hl,last⟩ := ((level (-1)).inter_right (isClosed_Iic (a := r))).exists_isGreatest
    ⟨w,⟨⟨hw.1,hw.2.trans rb⟩,ew⟩,hw.2⟩
  have lr : l ≤ r := hl.2
  have el : g l = -1 := hl.1.2
  have al := hl.1.1.1
  refine ⟨l,r,lr,Set.Icc_subset_Icc al rb,el,er,?_⟩
  rintro t ⟨lt,tr⟩
  rw [abs_le]
  constructor
  · by_contra! bad
    obtain ⟨s,hs,es⟩ := intermediate_value_Icc tr
      (cg.mono (Set.Icc_subset_Icc (al.trans lt) rb))
      (show (-1:ℝ) ∈ Set.Icc (g t) (g r) from ⟨bad.le,by linarith⟩)
    have sl : s ≤ l := last ⟨⟨⟨al.trans (lt.trans hs.1),hs.2.trans rb⟩,es⟩,hs.2⟩
    rw [le_antisymm hs.1 (sl.trans lt)] at bad
    linarith
  · by_contra! bad
    obtain ⟨s,hs,es⟩ := intermediate_value_Icc (al.trans lt)
      (cg.mono (Set.Icc_subset_Icc le_rfl (tr.trans rb)))
      (show (1:ℝ) ∈ Set.Icc (g a) (g t) from ⟨by linarith,bad.le⟩)
    have rs : r ≤ s := first ⟨⟨hs.1,hs.2.trans (tr.trans rb)⟩,es⟩
    rw [le_antisymm (tr.trans rs) hs.2] at bad
    linarith

private def Cross (S : Set R3) (u : R3 → ℝ) (A : Set R3) :=
  ∃ (a b : ℝ) (γ : ℝ → R3), a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧
    Set.MapsTo γ (Set.Icc a b) S ∧ u (γ a) = -1 ∧ u (γ b) = 1 ∧ A = γ '' Set.Icc a b

private lemma pushArc {S U A : Set R3} {u v : R3 → ℝ}
    (path : Cross S u A) (F : R3 → R3) (cf : ContinuousOn F S) (cv : Continuous v)
    (edge : ∀ x ∈ S, (u x = -1 → v (F x) ≤ -1) ∧ (u x = 1 → 1 ≤ v (F x)) ∧
      (|v (F x)| ≤ 1 → F x ∈ U)) :
    ∃ B, Cross U v B ∧ ∀ y ∈ B, ∃ x ∈ A, x ∈ S ∧ F x = y := by
  obtain ⟨a,b,g,ab,cg,mg,ga,gb,rfl⟩ := path
  have c := cf.comp cg mg
  obtain ⟨l,r,lr,sub,el,er,mid⟩ := cutArc (v ∘ F ∘ g) a b ab
    (cv.comp_continuousOn c) ((edge _ (mg (Set.left_mem_Icc.mpr ab))).1 ga)
      ((edge _ (mg (Set.right_mem_Icc.mpr ab))).2.1 gb)
  refine ⟨_,⟨l,r,F ∘ g,lr,c.mono sub,?_,el,er,rfl⟩,?_⟩
  · exact fun t ht => (edge _ (mg (sub ht))).2.2 (mid t ht)
  · rintro _ ⟨t,ht,rfl⟩
    exact ⟨g t,⟨t,sub ht,rfl⟩,mg (sub ht),rfl⟩
theorem solution (Φ : ℝ → R3 → R3) (hΦ : IsABCFlow Φ) :
    ∃ (T : ℕ) (D W : ℝ) (L : Bool → ℝ) (S : Bool → Set R3) (P : Set (Set R3)),
      1 ≤ T ∧ 0 ≤ W ∧ W < D ∧
      (∀ i, 0 < L i ∧ L i + W ≤ (T : ℝ)) ∧
      (∃ A ∈ P, ∀ x ∈ A, InBox x) ∧
      (∀ A ∈ P, Set.Nonempty A) ∧
      (∀ A ∈ P, ∀ i, ∃ B ∈ P, ∀ y ∈ B, ∃ x ∈ A,
        (∃ p ∈ S i, ∃ m : Fin 3 → ℤ, ∀ k, x k = p k + (m k : ℝ) * (2 * Real.pi)) ∧
        ∃ t ∈ Set.Icc (L i) (L i + W), Φ t x = y) ∧
      (∀ i, IsCompact (S i)) ∧
      (∀ i j, ∀ x ∈ S i, ∀ y ∈ S j, ∀ t ∈ Set.Icc (0 : ℝ) D,
        torusDist (Φ t x) y = 0 → i = j ∧ t = 0) := by
  obtain ⟨B,u,Q,V,n,m,L,lo,hi,box,⟨γ,cγ,mγ,left,right⟩,hc,hn,clock,cv,start,stop,steps⟩ :=
    OpenProblems.QEDM045Aux.rectangle_chains Φ hΦ
  let P : Set (Set R3) := {A | ∃ C, Cross B u C ∧ ∃ d : Fin 3 → ℤ,
      A = (fun x => x + shift d) '' C}
  refine ⟨239,1/100,1/500,L,fun i => Q i 0,P,by decide,by norm_num,by norm_num,?_,?_,?_,?_,hc,hn⟩
  · intro i
    exact ⟨(clock i).1,by norm_num; exact (clock i).2.1⟩
  · refine ⟨γ '' Set.Icc (-1) 1,⟨_,⟨-1,1,γ,by norm_num,cγ,mγ,left,right,rfl⟩,0,?_⟩,?_⟩
    · have hz : shift 0 = 0 := by ext; simp [shift]
      simp [hz]
    · rintro _ ⟨t,ht,rfl⟩
      exact box _ (mγ ht)
  · rintro _ ⟨_,⟨a,b,g,ab,_,_,_,_,rfl⟩,d,rfl⟩
    exact ⟨_,⟨g a,⟨a,Set.left_mem_Icc.mpr ab,rfl⟩,rfl⟩⟩
  rintro _ ⟨C,path,d,rfl⟩ i
  obtain ⟨_,_,loN,hiN,lo0,hi0⟩ := clock i
  have reach (k : ℕ) (hk : k ≤ n i) :
      ∃ E, Cross (Q i k) (V i k) E ∧ ∀ y ∈ E, ∃ x ∈ C, x ∈ Q i 0 ∧
        ∃ t ∈ Set.Icc (lo i k) (hi i k), Φ t x = y := by
    induction k with
    | zero =>
      obtain ⟨E,hE,back⟩ := pushArc (U := Q i 0) path id continuous_id.continuousOn
        (cv i 0) (start i)
      refine ⟨E,hE,?_⟩
      intro y hy
      obtain ⟨x,hx,hb,eq⟩ := back y hy
      have eq' : x = y := eq
      subst y
      have bx : x ∈ Q i 0 := by
        obtain ⟨a,b,g,ab,cg,mg,ga,gb,rfl⟩ := hE
        obtain ⟨t,ht,rfl⟩ := hy
        exact mg ht
      exact ⟨x,hx,bx,0,by simp [lo0,hi0],(hΦ x).1⟩
    | succ k ih =>
      obtain ⟨E,hE,back⟩ := ih (by omega)
      obtain ⟨F,cF,edge⟩ := steps i k hk
      obtain ⟨G,hG,pre⟩ := pushArc (U := Q i (k+1)) hE F cF (cv i (k+1))
        (fun x hx => ⟨(edge x hx).1,(edge x hx).2.1,(edge x hx).2.2.1⟩)
      refine ⟨G,hG,?_⟩
      intro y hy
      obtain ⟨z,hz,qz,rfl⟩ := pre y hy
      obtain ⟨x,hx,qx,r,⟨rl,ru⟩,hr⟩ := back z hz
      obtain ⟨s,⟨sl,su⟩,hs⟩ := (edge z qz).2.2.2
      exact ⟨x,hx,qx,r+s,⟨by linarith,by linarith⟩,by rw [flow_add Φ hΦ,hr,hs]⟩
  obtain ⟨E,⟨a,b,g,ab,cg,mg,ga,gb,rfl⟩,back⟩ := reach (n i) le_rfl
  let f : ℝ → R3 := fun t => g t - shift (m i)
  have path' : Cross B u (f '' Set.Icc a b) := by
    refine ⟨a,b,f,ab,cg.sub continuousOn_const,fun t ht => (stop i _ (mg ht)).1,?_,?_,rfl⟩
    · exact (stop i _ (mg (Set.left_mem_Icc.mpr ab))).2.trans ga
    · exact (stop i _ (mg (Set.right_mem_Icc.mpr ab))).2.trans gb
  refine ⟨_,⟨_,path',m i+d,rfl⟩,?_⟩
  rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
  obtain ⟨x,hx,qx,s,⟨sl,su⟩,eq⟩ := back _ ⟨t,ht,rfl⟩
  refine ⟨_,⟨x,hx,rfl⟩,⟨x,qx,d,fun _ => rfl⟩,s,⟨loN.trans sl,su.trans hiN⟩,?_⟩
  rw [shiftFlow Φ hΦ,eq]
  funext j
  simp [f,shift]
  ring
