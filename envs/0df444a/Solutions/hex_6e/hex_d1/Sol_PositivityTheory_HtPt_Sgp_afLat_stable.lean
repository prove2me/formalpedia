-- Prove2me | solution 1 for PositivityTheory.HtPt.Sgp.afLat_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:48:56.331066+00:00
-- url     : https://prove2.me/submissions/146d6734-07ac-4b11-8243-0ed0ddde23b6

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_f9.hex_fa.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FormMemLin
import Definitions.hex_d1.hex_c5.Def_ReciprocityTheory_DualLattices_PrimeHopfOrderOfAddEquiv
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_1d.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsDualOf
import Theorems.hex_50.hex_b7.Thm_PositivityTheory_HtPt_Sgp_co_surj
import Theorems.hex_77.hex_c9.Thm_PositivityTheory_HtPt_Sgp_sum_co_sub
import Theorems.hex_c2.hex_6c.Thm_PositivityTheory_HtPt_Sgp_Jm_mul_Pm
import Theorems.hex_7a.hex_cb.Thm_PositivityTheory_HtPt_Sgp_vecMul_Ma
import Theorems.hex_6b.hex_b5.Thm_PositivityTheory_HtPt_Sgp_alg_mem_pInt
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT



set_option autoImplicit false
open NumberField ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.Num.FamEx
open PositivityTheory.Xgn.TestGroupPoint
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Sgp
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable {R : Type} [CommRing R]
variable {σ : 𝓞 E →+* R} {s : Module.Free.ChooseBasisIndex ℤ (𝓞 E) → R}
variable {C : Type} [Field C] [Algebra R C]
namespace PositivityTheory.HtPt.Sgp
theorem _root_.solution {p : ℕ} [NeZero p] (h : IsDualOf σ s)
    (φ : (Ix E n → ZMod p) ≃+ TestPt.NAdd E n p) (hφ : ∀ x, φ (co p x) = mkN p x)
    (M : Submodule R (TestPt.NAdd E n p → C))
    (hact : ∀ (a : 𝓞 E), ∀ f ∈ M, (fun x : TestPt.NAdd E n p => f fun i => Ideal.Quotient.mk _ a * x i) ∈ M)
    (MM : Submodule R ((Ix E n → ZMod p) → C)) (hMM : ∀ g, g ∈ MM ↔ ∃ f ∈ M, (fun x => f (φ x)) = g) :
    ∀ l ∈ afLat p MM, l ᵥ* (Jm n s * Pm n σ) ∈ afLat p MM := by
  have hMa : ∀ a : 𝓞 E, ∀ l ∈ afLat p MM, l ᵥ* Ma R n a ∈ afLat p MM := by
    intro a l hl
    obtain ⟨g, hg, hgl⟩ := hl
    obtain ⟨f, hf, rfl⟩ := (hMM g).1 hg
    refine ⟨fun x => f (fun i => Ideal.Quotient.mk _ a * φ x i), (hMM _).2 ⟨_, hact a f hf, rfl⟩, ?_⟩
    intro x
    obtain ⟨y, rfl⟩ := co_surj (E := E) (n := n) p x
    have hy : (fun i => Ideal.Quotient.mk (Ideal.span {(p : 𝓞 E)}) a * φ (co p y) i) = φ (co p (a • y)) := by
      rw [hφ, hφ]
      funext i
      simp [mkN]
    show f (fun i => Ideal.Quotient.mk (Ideal.span {(p : 𝓞 E)}) a * φ (co p y) i) - _ ∈ _
    rw [hy]
    have h1 := hgl (co p (a • y))
    have h2 := alg_mem_pInt (C := C) (sum_co_sub p (l ᵥ* Ma R n a) y)
    have h3 := alg_mem_pInt (C := C) (sum_co_sub p l (a • y))
    rw [vecMul_Ma] at h2
    rw [map_sub] at h2 h3
    convert Submodule.sub_mem _ (Submodule.add_mem _ h1 h3) h2 using 1
    ring
  intro l hl
  rw [Jm_mul_Pm h]
  have hsum : l ᵥ* (∑ k, s k • Ma R n (RingOfIntegers.basis E k)) =
      ∑ k, s k • (l ᵥ* Ma R n (RingOfIntegers.basis E k)) := by
    funext m
    simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun m' _ => ?_))
    ring
  rw [hsum]
  exact Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (hMa _ l hl))
end PositivityTheory.HtPt.Sgp
