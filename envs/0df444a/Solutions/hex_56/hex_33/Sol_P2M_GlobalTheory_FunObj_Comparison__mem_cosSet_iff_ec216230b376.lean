-- Prove2me | solution 1 for P2M_GlobalTheory_FunObj_Comparison__mem_cosSet_iff_ec216230b376
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:43:27.443656+00:00
-- url     : https://prove2.me/submissions/4bed5ac9-e6de-417f-83de-508f25e76dff

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Definitions.hex_61.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IterPrincipalSpec
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Theorems.hex_5d.hex_b1.Thm_P2M_GlobalTheory_FunObj_Comparison__mem_idS_modul_08c1cbfbaed1
import Theorems.hex_83.hex_5f.Thm_P2M_GlobalTheory_FunObj_Comparison__fr_smul_6fa0cb7c0277
import Theorems.hex_cf.hex_01.Thm_P2M_GlobalTheory_FunObj_Comparison__fr_sub_map_edb03ca92526
import Theorems.hex_d9.hex_87.Thm_P2M_GlobalTheory_FunObj_Comparison__v_mul_add_le_ff733a32ef59
import Theorems.hex_1a.hex_f4.Thm_P2M_GlobalTheory_FunObj_Comparison__cpt_mul_mem_922193c732da
import Theorems.hex_4c.hex_ff.Thm_P2M_GlobalTheory_FunObj_Comparison__mem_hatMx_iff_92bd790438da
import Theorems.hex_bd.hex_13.Thm_P2M_GlobalTheory_FunObj_Comparison__fr_mem_idS_1f7877788766
import Theorems.hex_6f.hex_b6.Thm_P2M_GlobalTheory_FunObj_Comparison__sub_mem_of_mk_eq_ee3b9e131a24
import Theorems.hex_92.hex_9c.Thm_P2M_GlobalTheory_FunObj_Comparison__cpt_idemSum_449d7de10902
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_77.hex_e9.Thm_GlobalTheory_FunObj_HatFrame_mem_hatMx_iff
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_fd.hex_a2.Thm_GlobalTheory_StdFrames_mem_OA_iff
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.Comparison₂
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
variable {m n : ℕ} {Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)} {Λ' : Submodule (𝓞 D.host.E) (Fin m → D.host.E)}
  {β : GL (Fin n) (EAf D)} {β' : GL (Fin m) (EAf D)}
namespace GlobalTheory.FunObj.Comparison₂
theorem _root_.solution (G : GridData L sc) (hβ : IsFrame β Λ) (hβ' : IsFrame β' Λ') {e : AE D} (he : IsIdemSum e G.pl.W0)
    (κ : Cos Λ Λ' G.modul) {x : Mx D m n} (hx : IsHalf e x) :
    x ∈ cosSet e κ ↔ ∀ w ∈ G.pl.W0, ∃ y : homLat Λ Λ', Cos.mk G.modul y = κ ∧ ∀ i j,
      Valued.v (cpt (D := D) w (fr β' β (x.map (toEAf D) - y.1.map (eToEAf D)) i j)) ≤ WithZero.exp (-(cosExp G w : ℤ)) := by
  obtain ⟨e0, e1, e2⟩ := cpt_idemSum he
  have k1 : ∀ (y : Matrix (Fin m) (Fin n) D.host.E) i j, (x - e • y.map (incA D)) i j = e * (x i j - incA D (y i j)) :=
    fun y i j => by rw [mul_sub, hx]; rfl
  have k2 : ∀ (y : Matrix (Fin m) (Fin n) D.host.E) i j, fr β' β ((x - e • y.map (incA D)).map (toEAf D)) i j =
      toEAf D e * fr β' β (x.map (toEAf D) - y.map (eToEAf D)) i j := fun y i j => by
    have : (x - e • y.map (incA D)).map (toEAf D) = toEAf D e • (x.map (toEAf D) - y.map (eToEAf D)) :=
      Matrix.ext fun i j => by rw [Matrix.map_apply, k1, RingHom.map_mul, RingHom.map_sub]; rfl
    rw [this, fr_smul]; rfl
  constructor
  · rintro ⟨-, y, hy, hz⟩ w hw
    refine ⟨y, hy, fun i j => ?_⟩
    obtain ⟨s, hs, h⟩ := ((mem_hatMx_iff hβ hβ' _ _).1 hz).2 i j
    have := (mem_idS_modul G s).1 hs w hw
    rwa [h.trans (k2 _ i j), RingHom.map_mul, e1 w hw, one_mul] at this
  · intro h
    obtain ⟨y, hy⟩ : ∃ y, Cos.mk G.modul y = κ := Submodule.Quotient.mk_surjective _ κ
    refine ⟨hx, y, hy, (mem_hatMx_iff hβ hβ' _ _).2
      ⟨fun i j => by rw [k1, RingHom.map_mul, e0, zero_mul], fun i j => ?_⟩⟩
    have k3 : ∀ w ∈ G.pl.W0, Valued.v (cpt (D := D) w (fr β' β ((x - e • y.1.map (incA D)).map (toEAf D)) i j)) ≤
        WithZero.exp (-(cosExp G w : ℤ)) := fun w hw => by
      obtain ⟨y', hy', h'⟩ := h w hw
      obtain ⟨s, hs, h2⟩ := fr_mem_idS hβ hβ' (sub_mem_of_mk_eq (hy'.trans hy.symm)) i j
      have h3 := (mem_idS_modul G s).1 hs w hw
      have h4 := (k2 y.1 i j).trans (congrArg (toEAf D e * ·) (fr_sub_map β' β (eToEAf D) _ y.1 y'.1 i j))
      rw [h2] at h3
      exact v_mul_add_le h4 (e1 w hw) (h' i j) h3
    refine ⟨⟨_, (mem_OA_iff _).2 fun w => ?_⟩, (mem_idS_modul G _).2 k3, rfl⟩
    by_cases hw : w ∈ G.pl.W0
    · exact (k3 w hw).trans (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega)
    · exact cpt_mul_mem (k2 y.1 i j) (e2 w hw)
end GlobalTheory.FunObj.Comparison₂
