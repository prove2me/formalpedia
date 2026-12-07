-- Prove2me | solution 1 for GlobalTheory.CoefInteg.psi_nsmul_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:14:30.407881+00:00
-- url     : https://prove2.me/submissions/18bf831f-64c8-43fd-a323-0939ff1c160a

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_82.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSeriesSummableOnCovolumeDomain
import Definitions.hex_0b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSquareIntegrable
import Definitions.hex_68.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyWeilMatrixCoeffFinitePointInvariant
import Definitions.hex_68.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeMultipleMemOpenLevel
import Definitions.hex_ec.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeFinitelyGenerated
import Definitions.hex_c1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenNsmulCompletedHomLatticeFiniteAdelic
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_4e.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableMatrixCoeffAdelicIsotropicPart
import Theorems.hex_29.hex_54.Thm_GlobalTheory_LatVac_char_sympl_eq_one
import Theorems.hex_d8.hex_13.Thm_GlobalTheory_Mem_CoefInv_symplO_nsmul
import Theorems.hex_e6.hex_1a.Thm_GlobalTheory_OrientedHeis_symplO_skew
import Theorems.hex_60.hex_d2.Thm_GlobalTheory_PlaceModel_symplO_skew
import Theorems.hex_71.hex_7c.Thm_GlobalTheory_RatSelfDual_symplO_nsmul
import Theorems.hex_0f.hex_9d.Thm_GlobalTheory_SplitScalar_latO_fin
import Theorems.hex_27.hex_ba.Thm_GlobalTheory_SplitScalar_symplO_real_fin
import Theorems.hex_6e.hex_ec.Thm_GlobalTheory_SplitScalar_symplO_skew
import Theorems.hex_76.hex_ec.Thm_GlobalTheory_SymplecticOrthogonalSesquilinear_symplO_alt
import Theorems.hex_a3.hex_3e.Thm_GlobalTheory_WeilVacMove_symplO_skew


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CoefInteg
open GlobalTheory.OrientedHeis GlobalTheory.FockCompare
open GlobalTheory.Ker (ipO)
variable {D : D7} {S T : HSp D}
set_option synthInstance.maxHeartbeats 200000
namespace GlobalTheory.CoefInteg
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
    {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)} (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT)
    {l l₁ k : WO S T} (hl : l ∈ latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True)
    (hl₁ : l₁ ∈ latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True)
    (N M : ℕ) (hk : (M • k - (1 : ℕ) • l₁).map (finPart D) = 0) : ψ (symplO S T (N • M • l) k) = 1 := by
  rw [one_smul] at hk
  have hNl := AddSubgroup.nsmul_mem _ hl N
  rw [smul_comm N M l, GlobalTheory.Mem.CoefInv.symplO_nsmul, show M • k = l₁ + (M • k - l₁) by abel,
    (GlobalTheory.SymplecticOrthogonalSesquilinear.symplO_alt D S T).2.1, ψ.map_add_eq_mul,
    GlobalTheory.LatVac.char_sympl_eq_one hψ hS hT hNl hl₁, one_mul,
    GlobalTheory.SplitScalar.symplO_skew S T (M • k - l₁) (N • l),
    GlobalTheory.SplitScalar.symplO_real_fin S T hk (GlobalTheory.SplitScalar.latO_fin hNl), neg_zero, ψ.map_zero_eq_one]
end GlobalTheory.CoefInteg
