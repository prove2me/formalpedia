-- Prove2me | solution 1 for GlobalTheory.BasePoint.smul_mem_latG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:52:29.281665+00:00
-- url     : https://prove2.me/submissions/737f3da2-1a5d-4dea-8688-a3e83bc01557

import Mathlib
import Definitions.hex_4d.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelPlaceDatumOverNumberField
import Definitions.hex_66.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIsometrySignFirst
import Definitions.hex_55.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonvanishingFiniteDatumDefiniteLift
import Definitions.hex_fc.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeEmbeddingIdealLevel
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_DatumFourier_mem_latG_one
import Theorems.hex_b2.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_normCc_mem_AA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.BasePoint
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.LevelDatum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.BasePoint
theorem _root_.solution {W : HSp D} {β : GL (Fin W.rank) (EAf D)} {Λ : Submodule (𝓞 D.host.E) (Fin W.rank → D.host.E)}
    (hβ : IsSDFrame W β Λ 1) {y : Fin W.rank → D.host.E} (hy : y ∈ Λ) :
    ((Ideal.absNorm D.host.ccK : ℕ) : D.host.E) • y ∈ latG W 1 :=
  Submodule.subset_span ⟨_, ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA.normCc_mem_AA D, y,
    (GlobalTheory.DatumFourier.mem_latG_one hβ _).2 hy, rfl⟩
end GlobalTheory.BasePoint
