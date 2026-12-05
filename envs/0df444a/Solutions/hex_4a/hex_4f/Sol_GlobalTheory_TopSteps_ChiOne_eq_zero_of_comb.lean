-- Prove2me | solution 1 for GlobalTheory.TopSteps.ChiOne.eq_zero_of_comb
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:21:36.349059+00:00
-- url     : https://prove2.me/submissions/0b9ffd30-b774-4255-b5a5-ccd9f85afdb8

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_87.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusGenDegreeHomToZlStatement
import Definitions.hex_0e.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClsEqHomModInertia
import Theorems.hex_2a.hex_6b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_AdmissibleCharUnramified_twCoef_chi_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.ChiOne
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open ReciprocityTheory.Def (Z1 H1)
open GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleCharUnramified GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing
variable {G : Type} [Group G] [TopologicalSpace G] {Qp LL O : Type} [Field Qp] [Field LL]
    [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL] (Γ : GalData G Qp LL O)
variable {X X' : Type} [AddCommGroup X] [Module O X] [AddCommGroup X'] [Module O X']
theorem solution {f f' : G → X} (hf : IsLcHom f) (hf' : IsLcHom f') (a b : O)
    (h : a • cl Γ f hf + b • cl Γ f' hf' = 0) (g : G) : a • f g + b • f' g = 0 := by
  unfold cl at h
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add,
    Submodule.Quotient.mk_eq_zero] at h
  have h' : ((a • coc Γ f hf + b • coc Γ f' hf' : ↥(Z1 (twCoef (Γ.Wchi 1) Γ.χ₁ X) ⊤)) : G → O ⊗[O] X) ∈
      ReciprocityTheory.Def.B1 (twCoef (Γ.Wchi 1) Γ.χ₁ X) ⊤ := h
  obtain ⟨m, -, hm⟩ := Submodule.mem_map.1 h'
  have h1 := congrFun hm g
  have h0 : (ReciprocityTheory.Def.d0 (twCoef (Γ.Wchi 1) Γ.χ₁ X) m) g = 0 := by
    show twCoef (Γ.Wchi 1) Γ.χ₁ X g m - m = 0
    rw [twCoef_chi_one, sub_self]
  rw [h0] at h1
  have h2 : a • ((1 : O) ⊗ₜ[O] f g) + b • ((1 : O) ⊗ₜ[O] f' g) = (0 : O ⊗[O] X) := h1.symm
  have h3 := congrArg (TensorProduct.lid O X) h2
  simpa using h3
