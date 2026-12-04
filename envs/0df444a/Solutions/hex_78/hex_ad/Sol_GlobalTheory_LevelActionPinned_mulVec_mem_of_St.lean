-- Prove2me | solution 1 for GlobalTheory.LevelActionPinned.mulVec_mem_of_St
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T21:44:05.22816+00:00
-- url     : https://prove2.me/submissions/972454b9-ed96-4569-8f6e-d0cb5093f70f

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_b2.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActLevOfLiftsOfEqOne
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_9c.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameUniformEmbeddingSecond
import Definitions.hex_5d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVecMemOfFrame
import Theorems.hex_9c.hex_ab.Thm_GlobalTheory_LevelActionPinned_mulVec_mem_of_frame
import Theorems.hex_d6.hex_75.Thm_GlobalTheory_LevelActionPinned_mem_latHat_iff
import Theorems.hex_e7.hex_7e.Thm_GlobalTheory_LevelActionPinned_latGHat_one
import Theorems.hex_e4.hex_e5.Thm_GlobalTheory_LevelActionPinned_map_finHom
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.LevelActionPinned
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj
  Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.LevelActionPinned
theorem _root_.solution {V : HSp D} {β : GL (Fin V.rank) (Lev.EAf D)}
    {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} (h : IsSDFrame V β Λ 1) {k : GA D V}
    (hk : Lev.finE V k ∈ Formalism.L2.DIV.St β) : ∀ w ∈ latGHat V 1, (finHom V k).val *ᵥ w ∈ latGHat V 1 := by
  obtain ⟨y, hy⟩ := hk
  exact mulVec_mem_of_frame (sw D) (SI D) β (mem_latHat_iff h) (latGHat_one V) _ _ (map_finHom hy)
end GlobalTheory.LevelActionPinned
