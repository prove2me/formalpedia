-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.rest5aMonoStep_of_B
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T02:00:43.794468+00:00
-- url     : https://prove2.me/submissions/71c33f6d-bc49-4923-96bf-5a82250fabbc

import Theorems.hex_5e.hex_6b.Thm_Formalism_MainNotions_PairMembershipBlocks_memAtG_of_B
import Theorems.hex_f5.hex_90.Thm_Formalism_MainNotions_PairMembershipBlocks_topDeg_castV
import Theorems.hex_59.hex_43.Thm_Formalism_MainNotions_PairMembershipBlocks_castV_inj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords

open Pointwise in
theorem r5_prod_mem {A R ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] (s : Finset ι)
    (T : ι → Set A) (g : ι → A) (hg : ∀ i ∈ s, g i ∈ Submodule.span R (T i)) :
    ∏ i ∈ s, g i ∈ Submodule.span R (∏ i ∈ s, T i) := by
  classical
  rw [← Submodule.prod_span]
  induction s using Finset.induction_on with
  | empty => simp [Submodule.one_eq_span]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Submodule.mul_mem_mul (hg a (Finset.mem_insert_self _ _))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

open Pointwise in
theorem solution (C CLa : ℝ) (h : PlanePairsOnBlocksAt C CLa) : Lemma5aMonomialAt C CLa := by
  intro p W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ j w n' m r _ _ TT L₁ L₂ de hh x lam0 aT bT a Y cpp c0 Dp cStar
    K _ _ hk hrk F nb B hD b ga hga
  obtain ⟨E', -, hgen⟩ := hD.2.2.2.1
  obtain ⟨xx, hxx, l, hl, hBeq, hBdeg⟩ := hgen b
  set dd : Fin n' → ℕ := fun t => G2d F (flatDeg lam0) E' t + topDeg ga t with hdd
  apply Formalism.MainNotions.PairMembershipBlocks.memAtG_of_B 0 (1 / 8) p O hk F (flatDeg lam0) Y
    (orbitWindowCount r de hh x) (goodG' r de hh x) (cPrime n' r TT.card c0 cpp cStar) dd
  · -- degree condition
    intro mo hmo t
    have h1 := MvPolynomial.support_map_subset _ _ hmo
    have h2 := MvPolynomial.support_mul _ _ h1
    rw [MvPolynomial.support_rename_of_injective
      (Formalism.MainNotions.PairMembershipBlocks.castV_inj hk)] at h2
    rw [MvPolynomial.support_monomial, if_neg one_ne_zero] at h2
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp h2
    rw [Finset.mem_singleton] at hz
    subst hz
    obtain ⟨b0, hb0, rfl⟩ := Finset.mem_image.mp hy
    have hdb := (MvPolynomial.mem_restrictSupport_iff _).mp hBdeg hb0
    simp only [Finsupp.add_apply, Finset.sum_add_distrib]
    have := Formalism.MainNotions.PairMembershipBlocks.topDeg_castV hk b0 t
    unfold topDeg at this
    rw [this, hdb t, hdd]
    rfl
  · -- block membership
    set S := memSubB 0 (1 / 8) p O hk F (flatDeg lam0) Y (orbitWindowCount r de hh x) (goodG' r de hh x)
      (cPrime n' r TT.card c0 cpp cStar) dd with hS
    let T : ℕ → Set (RRing O n' (r + K)) := fun i => (phSeg O K p F (i : ℤ)) '' (pairSet O r K F (i : ℤ) (g2mg p n' r K F (flatDeg lam0) (mStar p F (r + K) (orbitWindowCount r de hh x) (p ^ goodG' r de hh x) (cPrime n' r TT.card c0 cpp cStar)) Y (i : ℤ)) (g2th p n' F (flatDeg lam0) (i : ℤ)))
    have hmemT : ∀ i ∈ range F.J, phSeg O K p F (i : ℤ) (xx i) ∈ Submodule.span O (T i) := by
      intro i _
      have hx' : xx i ∈ Submodule.span O (pairSet O r K F (i : ℤ) (g2mg p n' r K F (flatDeg lam0) (mStar p F (r + K) (orbitWindowCount r de hh x) (p ^ goodG' r de hh x) (cPrime n' r TT.card c0 cpp cStar)) Y (i : ℤ)) (g2th p n' F (flatDeg lam0) (i : ℤ))) := (Submodule.mem_inf.mp (hxx i)).1
      have hm := Submodule.mem_map_of_mem (f := (phSeg O K p F (i : ℤ)).toLinearMap) hx'
      rw [Submodule.map_span, AlgHom.coe_toLinearMap] at hm
      exact hm
    have hprod := r5_prod_mem (R := O) (range F.J) T (fun i => phSeg O K p F (i : ℤ) (xx i)) hmemT
    have key : ∀ P ∈ Submodule.span O (∏ i ∈ range F.J, T i),
        MvPolynomial.map (algebraMap O (KK O)) (rename (castV hk) (P * monomial l 1) * monomial ga 1) ∈ S := by
      intro P hP
      induction hP using Submodule.span_induction with
      | mem P hP =>
        obtain ⟨g, hg, rfl⟩ := (Set.mem_finsetProd _ _ _).mp hP
        have hex : ∀ i ∈ range F.J, ∃ y ∈ (pairSet O r K F (i : ℤ) (g2mg p n' r K F (flatDeg lam0) (mStar p F (r + K) (orbitWindowCount r de hh x) (p ^ goodG' r de hh x) (cPrime n' r TT.card c0 cpp cStar)) Y (i : ℤ)) (g2th p n' F (flatDeg lam0) (i : ℤ))), phSeg O K p F (i : ℤ) y = g i := fun i hi => hg hi
        choose! y hy hyg using hex
        let y' : ℤ → SegRing O r K := fun z => y z.toNat
        have hprodeq : ∏ i ∈ range F.J, g i = ∏ i ∈ range F.J, phSeg O K p F (i : ℤ) (y' (i : ℤ)) := by
          apply Finset.prod_congr rfl
          intro i hi
          simp only [y', Int.toNat_natCast]
          exact (hyg i hi).symm
        rw [hprodeq]
        exact h p W Qq O Kf ι σ j w n' m r TT L₁ L₂ de hh x lam0 aT bT a Y cpp c0 Dp cStar K hk hrk F nb B hD E' y'
          (fun i hi => by simpa only [y', Int.toNat_natCast] using hy i (Finset.mem_range.mpr hi)) l hl ga hga
      | zero => simpa using S.zero_mem
      | add P Q _ _ hP hQ =>
        simp only [add_mul, map_add]
        exact S.add_mem hP hQ
      | smul c P _ hP =>
        rw [smul_mul_assoc, map_smul, smul_mul_assoc, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C,
          ← MvPolynomial.smul_eq_C_mul]
        exact S.smul_mem _ hP
    rw [hBeq]
    exact key _ hprod
