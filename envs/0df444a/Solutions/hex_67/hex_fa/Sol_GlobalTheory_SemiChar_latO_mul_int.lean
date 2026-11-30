-- Prove2me | solution 1 for GlobalTheory.SemiChar.latO_mul_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:58:45.050859+00:00
-- url     : https://prove2.me/submissions/27c848c8-7be5-4d2b-ac5f-6fad7efa11e6

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_98.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsArchimedeanAdeleChartOfRealChart
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_4d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDualStatement
import Definitions.hex_e3.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HomSymplecticHalfFormAlgebraicLawsContinuousStatement
import Definitions.hex_bd.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsSemicharacterCompletedSelfDualLattice
import Theorems.hex_1e.hex_02.Thm_GlobalTheory_SemiChar_map_mul_add
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SemiChar
variable {D : D7}
namespace GlobalTheory.SemiChar
theorem _root_.solution (S T : HSp D) (LS : Set (Fin S.rank → D.host.E)) (LT : Set (Fin T.rank → D.host.E))
    (P : HeightOneSpectrum (𝓞 D.host.F) → Prop) (b : 𝓞 D.host.E) :
    ∀ l ∈ latO S T LS LT P, l.map (fun z => incA D (b : D.host.E) * z) ∈ latO S T LS LT P := by
  intro l hl
  induction hl using AddSubgroup.closure_induction with
  | mem w hw =>
    obtain ⟨α, h1, h2, a, ha, s, hs, t, ht, rfl⟩ := hw
    refine AddSubgroup.subset_closure ⟨α, h1, h2, b • a, Submodule.smul_mem (D.host.AA : Submodule (𝓞 D.host.E) D.host.E) b ha,
      s, hs, t, ht, ?_⟩
    funext i j
    show ((1 : AF D.host.F) ⊗ₜ[D.host.F] (b : D.host.E)) * (_ ⊗ₜ[D.host.F] _) = (_ ⊗ₜ[D.host.F] _)
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    congr 1
    show (b : D.host.E) * _ = (b : D.host.E) * a * _ * _
    ring
  | zero =>
    have : (0 : WO S T).map (fun z => incA D (b : D.host.E) * z) = 0 := by funext i j; exact mul_zero _
    rw [this]; exact AddSubgroup.zero_mem _
  | add x y _ _ hx hy => rw [map_mul_add]; exact AddSubgroup.add_mem _ hx hy
  | neg x _ hx =>
    have : (-x).map (fun z => incA D (b : D.host.E) * z) = -x.map (fun z => incA D (b : D.host.E) * z) := by
      funext i j; exact mul_neg _ _
    rw [this]; exact AddSubgroup.neg_mem _ hx
end GlobalTheory.SemiChar
