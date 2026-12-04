-- Prove2me | solution 1 for GlobalTheory.GeoLevel.exists_root_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:03:55.787359+00:00
-- url     : https://prove2.me/submissions/e608107e-da8b-4d0a-945b-221ba5965bd4

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_c5.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIdeleExistsLocalApprox
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_89.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharEqProdLocalComponentsApproximating
import Definitions.hex_8b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormOneRootCongruentOddHostField
import Definitions.hex_cb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAtDetRootCongOneOddEqOne
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_ce.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetReducedBlockEqResidueDet
import Theorems.hex_ed.hex_ad.Thm_GlobalTheory_GeoLevel_unswap_swap
import Theorems.hex_06.hex_18.Thm_GlobalTheory_GeoLevel_char_finUnit
import Theorems.hex_1c.hex_a2.Thm_GlobalTheory_GeoLevel_swap_int
import Theorems.hex_15.hex_60.Thm_GlobalTheory_GeoLevel_exists_det_of_lift
import Theorems.hex_6b.hex_95.Thm_GlobalTheory_GeoLevel_isDetRoot_of_fin
import Theorems.hex_25.hex_83.Thm_GlobalTheory_GeoLevel_exists_root_half
import Theorems.hex_41.hex_f9.Thm_GlobalTheory_GeoLevel_resS_sum_left
import Theorems.hex_32.hex_3b.Thm_GlobalTheory_GeoLevel_resS_sum_right
import Theorems.hex_ec.hex_83.Thm_GlobalTheory_GeoLevel_map_coe_sum
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_fa.hex_30.Thm_GlobalTheory_DetRootCong_exists_idele
import Theorems.hex_dd.hex_53.Thm_GlobalTheory_RecDict_det_finHom_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Links
  Formalism.L2.JoinChr Formalism.L2.Host Formalism.L2.DIV Formalism.IndefR.Lev
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GeoLevel
variable {D : D7}
set_option maxHeartbeats 400000
namespace GlobalTheory.GeoLevel
theorem _root_.solution {V : HSp D} {β : GL (Fin V.rank) (EAf D)} {L : LevDat D.host.E ℂ V.rank} (hr : L.r = V.rank)
    {g₀ : G0 L.Pg L.r} {k : GA D V} (hk : IsLevelLift V β L g₀ k) {c : (AE D)ˣ →* Circle} {χ : HChar D.host.E} (hc : ChrEq c χ)
    (ht : ∀ P, χ.TameAt P) (m : ℕ) (hun : ∀ P : Pl D.host.E, (m : 𝓞 D.host.E) ∉ P.asIdeal → χ.UnrAt P)
    (ch : ∀ P : Pl D.host.E, (kP P)ˣ →* ℂˣ) (hres : ∀ P ∈ L.Pg, IsRes χ P (ch P)) (a b s s' : 𝓞 D.host.E)
    (hb : (b : D.host.E) = star (a : D.host.E)) (hs : a + b = 1 + m * s) (hs' : a * b = m * s')
    (hin : ∀ P ∈ L.Pg, a ∈ P.asIdeal ∧ (m : 𝓞 D.host.E) ∈ P.asIdeal)
    (hout : ∀ P ∉ L.Pg, (m : 𝓞 D.host.E) ∈ P.asIdeal → b ∈ P.asIdeal) :
    ∃ x, FinUnit x ∧ IsDetRoot V k x ∧
      ((c x : Circle) : ℂ) = ∏ P : L.Pg, ((ch P.1 (Matrix.GeneralLinearGroup.det (g₀ P)) : ℂˣ) : ℂ) := by
  obtain ⟨U, hU, hUP⟩ := exists_det_of_lift hr hk
  obtain ⟨y, y', hy, hy', hyy, hroot, p, hp, hyp⟩ := exists_root_half m U a b s s' hb hs hs'
    (by rw [hU]; exact GlobalTheory.RecDict.det_finHom_norm V k)
  obtain ⟨x, hx1, hx2, hx3⟩ := GlobalTheory.DetRootCong.exists_idele D y y' hyy
  have hx : FinUnit x := ⟨hx1, hx2 ▸ hy, hx3 ▸ hy'⟩
  refine ⟨x, hx, isDetRoot_of_fin hk.1 hx1 (by rw [hx2, ← hU]; exact hroot), ?_⟩
  let p' : Formalism.L2.Herm.intAf D.host.F D.host.E := ⟨swapAE D p, swap_int hp⟩
  refine char_finUnit hc ht L.Pg ch hres hx (oToS _ _ a + oToS _ _ b * U + oToS _ _ m * p') ?_ _ (fun P => ?_) fun P hP => ?_
  · rw [hx2, hyp, ← unswap_swap p]
    exact map_coe_sum _ (unswap D) _ _ U _ p' m (map_natCast _ m)
  · exact (hUP P).trans (resS_sum_left P.1 U p' hs (hin P.1 P.2).2 (hin P.1 P.2).1).symm
  · by_cases hm : (m : 𝓞 D.host.E) ∈ P.asIdeal
    · exact Or.inr (resS_sum_right P U p' hs hm (hout P hP hm))
    · exact Or.inl (hun P hm)
end GlobalTheory.GeoLevel
