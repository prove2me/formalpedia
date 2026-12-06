-- Prove2me | solution 2 for GlobalTheory.FrameCompact.frameHom_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:47:55.443268+00:00
-- url     : https://prove2.me/submissions/b4251f02-c1eb-4264-8e42-c54926c230e9

import Mathlib
import Definitions.hex_b5.hex_5d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AutomorphicFormsFiniteIdeal_b0faf62f09419ac0
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmoothFunctionsOfClosedRightDerivatives
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_7e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BoundedSubgroupOfIndefiniteUnitaryEqMaximalCompaStatement
import Definitions.hex_01.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsMaxCompactRealPointsOfOrthonormalFrames
import Theorems.hex_fb.hex_ab.Thm_GlobalTheory_FrameCompact_frameHom_spec
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_Published_AutFin_isAtTau_kAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory GlobalTheory.AutFinLit GlobalTheory.Published.AutFin
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies (LieAt LieInf atPlace IsExpFam IsSmoothInf wordDer)
open scoped TensorProduct DirectSum Classical
noncomputable section
open GlobalTheory GlobalTheory.FrameCompact
open GlobalTheory.SmoothForms Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D}
  {ε : D.what₂.Tau → Fin V.rank → Bool} {fr : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ}
namespace GlobalTheory.FrameCompact
theorem _root_.solution (hθ : IsInfFam θ) (R : RealPoints θ V) (h : IsFrameFam V ε fr) (τ : D.what₂.Tau)
    (k : Formalism.REAL.KG (ε τ)) : frameHom R h (Pi.mulSingle τ k) = kAt θ V τ (ε τ) (fr τ) k := by
  have a := frameHom_spec R h (Pi.mulSingle τ k)
  have b := isAtTau_kAt θ V hθ τ (h τ).1 (h τ).2 k
  refine R.2.2.1 _ a.1 _ b.1 fun τ' => ?_
  rw [a.2]
  by_cases c : τ' = τ
  · subst c
    rw [b.2.1, Pi.mulSingle_eq_same]
  · rw [b.2.2 _ c, Pi.mulSingle_eq_of_ne c]
    change (fr τ')⁻¹ * 1 * fr τ' = 1
    rw [Matrix.mul_one, nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (h τ').1)]
end GlobalTheory.FrameCompact
