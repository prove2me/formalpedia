-- Prove2me | solution 1 for GlobalTheory.LiftCong.mem_idS_of_resS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:21:01.619791+00:00
-- url     : https://prove2.me/submissions/66b28be4-8c06-4293-a905-eadb7ecd7e1c

import Mathlib
import Definitions.hex_39.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPinnedOfIsUnf
import Definitions.hex_49.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PrincipalLevelEqHalfMarkingStabilizer
import Definitions.hex_71.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelLiftFiniteCongruence
import Theorems.hex_b9.hex_75.Thm_Formalism_L2_DIV_resS_oToS
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_TCPf_IsTayF_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke.LatticeBasisLifts GlobalTheory.GeoLevel
open GlobalTheory.Member (FinCong IotaOK)
open GlobalTheory.LevelCusp (IsMatch)
open GlobalTheory.Dict (castFr)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LiftCong
namespace GlobalTheory.LiftCong
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (I : Ideal (𝓞 E)) (h0 : I ≠ ⊥) (hI : I.IsRadical) (s : Formalism.L2.Herm.intAf F E)
    (hs : ∀ w : Formalism.L2.DIV.Pl E, I ≤ w.asIdeal → Formalism.L2.DIV.resS F w s = 0) : s ∈ Formalism.L2.DIV.idS F I := by
  obtain ⟨q, hq⟩ := Formalism.L2.DIV.cmpS_surj (F := F) I h0 (Ideal.Quotient.mk _ s)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hd : Formalism.L2.DIV.oToS F E a - s ∈ Formalism.L2.DIV.idS F I := Ideal.Quotient.eq.1 hq
  have ha : a ∈ I := by
    apply hI
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro J ⟨hJ, hp⟩
    let w : Formalism.L2.DIV.Pl E := ⟨J, hp, fun h => h0 (le_bot_iff.1 (h ▸ hJ))⟩
    have h1 : Formalism.L2.DIV.resS F w (Formalism.L2.DIV.oToS F E a - s) = 0 := by
      have : Formalism.L2.DIV.idS F I ≤ RingHom.ker (Formalism.L2.DIV.resS F w) := by
        refine Ideal.map_le_iff_le_comap.2 fun b hb => ?_
        rw [Ideal.mem_comap, RingHom.mem_ker, Formalism.L2.DIV.resS_oToS]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (hJ hb)
      exact this hd
    rw [map_sub, hs w hJ, sub_zero, Formalism.L2.DIV.resS_oToS] at h1
    exact Ideal.Quotient.eq_zero_iff_mem.1 h1
  have := sub_mem (Ideal.mem_map_of_mem (Formalism.L2.DIV.oToS F E) ha) hd
  rwa [sub_sub_cancel] at this
end GlobalTheory.LiftCong
