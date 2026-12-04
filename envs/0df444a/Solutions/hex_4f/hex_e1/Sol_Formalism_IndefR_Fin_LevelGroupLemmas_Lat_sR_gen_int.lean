-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.Lat.sR_gen_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:14:06.810914+00:00
-- url     : https://prove2.me/submissions/66676cfa-f163-4d3f-8be0-dfd351823b12

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
import Theorems.hex_90.hex_86.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_sR_eTo
import Theorems.hex_d0.hex_28.Thm_P2M_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_isIntegral_star__f5585eb4772a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas Formalism.IndefR.Fin.LevelGroupLemmas.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
  (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E))
variable {S T ΛS ΛT}
namespace Formalism.IndefR.Fin.LevelGroupLemmas.Lat
theorem _root_.solution {a : D.host.E} {α : Af D.host.F} (hα : α ∈ intAf D.host.F) {n : ℕ} {o : 𝓞 D.host.E}
    (ho : (o : D.host.E) = (n : D.host.E) * a) :
    (n • sR D (eToEAf D a * ((1 : D.host.E) ⊗ₜ[D.host.F] α)) : EAf D) ∈ Formalism.L2.Herm.intAf D.host.F D.host.E := by
  have h1 : sR D (eToEAf D a * ((1 : D.host.E) ⊗ₜ[D.host.F] α)) =
      eToEAf D (star a) * ((1 : D.host.E) ⊗ₜ[D.host.F] α) := by
    rw [map_mul, sR_eTo]; congr 1; show (star (1 : D.host.E)) ⊗ₜ[D.host.F] α = _; rw [star_one]
  have h2 : (n : EAf D) * eToEAf D (star a) = eToEAf D (star (o : D.host.E)) := by
    rw [ho, star_mul, star_natCast, map_mul, map_natCast, mul_comm]
  rw [h1, nsmul_eq_mul, ← mul_assoc, h2]
  exact mul_mem (Subring.subset_closure (Or.inl ⟨⟨_, ⟨⟨_, isIntegral_star' o⟩, rfl⟩⟩, rfl⟩))
    (Subring.subset_closure (Or.inr ⟨⟨α, fun v => hα v⟩, rfl⟩))
end Formalism.IndefR.Fin.LevelGroupLemmas.Lat
