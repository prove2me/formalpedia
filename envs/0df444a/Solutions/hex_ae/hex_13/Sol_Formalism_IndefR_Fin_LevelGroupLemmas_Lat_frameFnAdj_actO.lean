-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.Lat.frameFnAdj_actO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:39:16.481371+00:00
-- url     : https://prove2.me/submissions/ea2e27ea-0ca0-458b-8d17-9e219a89d9c4

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
import Theorems.hex_a6.hex_bc.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_frMapAdj_actO
import Theorems.hex_6a.hex_5f.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_isIntM_intM
import Theorems.hex_5e.hex_2f.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_isIntM_mul
import Theorems.hex_26.hex_eb.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_isIntM_mul_right_iff
import Theorems.hex_31.hex_50.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_isIntM_mul_left_iff
import Theorems.hex_b0.hex_24.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_redM_mul_intM
import Theorems.hex_b4.hex_fe.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_redM_intM_mul
import Theorems.hex_52.hex_0b.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_isHalf_actO_iff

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
set_option maxHeartbeats 2000000
namespace Formalism.IndefR.Fin.LevelGroupLemmas.Lat
theorem _root_.solution {βS : GL (Fin S.rank) (EAf D)} {βT : GL (Fin T.rank) (EAf D)} (e : AE D)
    (G : (∀ PP : Formalism.L2.DIV.Pl D.host.E, Matrix (Fin S.rank) (Fin T.rank) (Formalism.L2.DIV.kP PP)) → ℂ)
    {g : GA D S} {h : GA D T} {yg : GL (Fin S.rank) ↥(Formalism.L2.Herm.intAf D.host.F D.host.E)}
    {yh : GL (Fin T.rank) ↥(Formalism.L2.Herm.intAf D.host.F D.host.E)}
    (hyg : frG S βS g = Formalism.L2.DIV.intGL D.host.F D.host.E S.rank yg)
    (hyh : frG T βT h = Formalism.L2.DIV.intGL D.host.F D.host.E T.rank yh) (x : WO S T) :
    frameFnAdj S T βS βT e G (actO S T g h x) =
      frameFnAdj S T βS βT e (fun U => G (fun PP =>
        (yg : Matrix (Fin S.rank) (Fin S.rank) _).map (Formalism.L2.DIV.resS D.host.F PP) * U PP *
          ((yh⁻¹ : GL (Fin T.rank) _) : Matrix (Fin T.rank) (Fin T.rank) _).map (Formalism.L2.DIV.resS D.host.F PP))) x := by
  have hinv : (frG T βT h)⁻¹ = Formalism.L2.DIV.intGL D.host.F D.host.E T.rank yh⁻¹ := by rw [hyh, map_inv]
  have hN : frMapAdj S T βS βT (actO S T g h x) = intM yg * frMapAdj S T βS βT x * intM yh⁻¹ := by
    rw [frMapAdj_actO, hinv, hyg]; rfl
  have hiff : (IsHalf e (actO S T g h x) ∧ IsIntM (frMapAdj S T βS βT (actO S T g h x))) ↔
      (IsHalf e x ∧ IsIntM (frMapAdj S T βS βT x)) := by
    rw [isHalf_actO_iff, hN, isIntM_mul_right_iff, isIntM_mul_left_iff]
  unfold frameFnAdj
  by_cases hc : IsHalf e x ∧ IsIntM (frMapAdj S T βS βT x)
  · rw [if_pos (hiff.2 hc), if_pos hc]
    congr 1
    funext PP
    rw [hN, redM_mul_intM PP (isIntM_mul (isIntM_intM yg) hc.2), redM_intM_mul PP hc.2]
  · rw [if_neg (fun h' => hc (hiff.1 h')), if_neg hc]
end Formalism.IndefR.Fin.LevelGroupLemmas.Lat
