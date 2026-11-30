-- Prove2me | solution 1 for GlobalTheory.Cusp.IsoFlag.mem_par_adelic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:09:48.774169+00:00
-- url     : https://prove2.me/submissions/111e3d3e-7813-4ba3-a2c7-9bda83194745

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Foundations_WittIndexEqZeroIff
import Theorems.hex_88.hex_4c.Thm_GlobalTheory_Cusp_mem_parab_of_adelic
import Theorems.hex_63.hex_9c.Thm_GlobalTheory_Cusp_IsoFlag_mapH_mem_par

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cusp
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups GlobalTheory.AutFunCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
open GlobalTheory.Cusp.IsoFlag
variable {V : HSpace E} (𝔉 : IsoFlag V)
open GlobalTheory.AdelicU
variable (hc : CMData F E)
variable {𝔉 hc} {g : GAd hc.sig V.gram}
namespace GlobalTheory.Cusp.IsoFlag
theorem _root_.solution : g ∈ 𝔉.par hc (AF F) ↔ (∀ w, projArch hc.sig V.gram w g ∈ 𝔉.par hc w.Completion) ∧
    ∀ v, proj hc.sig V.gram v g ∈ 𝔉.par hc (Fv F v) :=
  ⟨fun h => ⟨fun _ => mapH_mem_par _ h, fun _ => mapH_mem_par _ h⟩, fun h => mem_par.2 fun i =>
    mem_parab_of_adelic (fun w => mem_par.1 (h.1 w) i) fun v => mem_par.1 (h.2 v) i⟩
end GlobalTheory.Cusp.IsoFlag
