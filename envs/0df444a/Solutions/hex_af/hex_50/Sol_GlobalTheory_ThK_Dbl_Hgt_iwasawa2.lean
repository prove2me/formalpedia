-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Hgt.iwasawa2
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:27:10.434326+00:00
-- url     : https://prove2.me/submissions/3f9ca6d8-512a-4d26-aa01-c658d5d7e58f

import Mathlib
import Definitions.hex_c2.hex_bf.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsStable
import Definitions.hex_0c.hex_22.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtFin
import Definitions.hex_1a.hex_d6.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtArch
import Definitions.hex_cd.hex_fb.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasAd
import Definitions.hex_84.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSiegelHProjArchEq
import Definitions.hex_f5.hex_a4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtExA
import Theorems.hex_14.hex_54.Thm_GlobalTheory_AdelicU_Frames_exists_isLatticeFrame_of_arch
import Theorems.hex_47.hex_0b.Thm_GlobalTheory_Doubling_HasIwasawa_adelic
import Theorems.hex_44.hex_df.Thm_GlobalTheory_Doubling_mem_KAd
import Theorems.hex_bf.hex_84.Thm_GlobalTheory_ThK_Dbl_Hgt_back_comm
import Theorems.hex_b5.hex_13.Thm_GlobalTheory_ThK_Dbl_Hgt_back_mem_par
import Theorems.hex_03.hex_b4.Thm_GlobalTheory_ThK_Dbl_Hgt_back_surj
import Theorems.hex_68.hex_82.Thm_GlobalTheory_ThK_Dbl_Hgt_det_ne
import Theorems.hex_81.hex_c2.Thm_GlobalTheory_ThK_Dbl_Hgt_exists_arch
import Theorems.hex_3b.hex_58.Thm_GlobalTheory_ThK_Dbl_Hgt_exists_scal
import Theorems.hex_38.hex_cf.Thm_GlobalTheory_ThK_Dbl_Hgt_isUnit_of_cartan
import Theorems.hex_b9.hex_4b.Thm_GlobalTheory_ThK_Dbl_Hgt_keeps_back
import Theorems.hex_dc.hex_61.Thm_P2M_GlobalTheory_ThK_Dbl_Hgt_hasIwasawa_fin__ba9e79fd2cf0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Hgt
open scoped Matrix TensorProduct NNReal
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Doubling GlobalTheory.CompanionTheory.IwaDbl GlobalTheory.WeilM
open GlobalTheory.CompanionTheory.IwaDbl.FrameCore
open Formalism.UG (cT bc)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
theorem solution {B : Base F E} (hB : B.IsGood σ) {r s : ℕ} (hY : Y.IsHerm σ B r s ∨ Y.IsSkew σ B r s) (x : G2 σ Y) :
    ∃ p : siegelOf (Equiv.refl (Fin n ⊕ Fin n)) (UG (cA σ) (dbl (incM F Y.J))).subtype, ∃ k ∈ stab2 σ Y B, x = p * k := by
  have hL : Y.L.IsLattice E := hY.elim (·.lat) (·.lat)
  obtain ⟨ξ, hξ, hh, hw⟩ := exists_scal hB hY
  choose M r h1 h2 h3 h4 using hw
  choose b hb hb' using fun w => exists_arch hB.cm (B.emb w) (h1 w) (isUnit_of_cartan (h2 w)) (h2 w) (h3 w) (h4 w)
  obtain ⟨a, -, ha⟩ := Frames.exists_isLatticeFrame_of_arch Y.L b
  obtain rfl : b = fun w => bc (compInf F E w) a := (funext ha).symm
  obtain ⟨g, rfl⟩ := back_surj hξ x
  obtain ⟨p, k, hk, rfl⟩ := HasIwasawa.adelic (a := a) (hasIwasawa_fin' hB hY (det_ne hY) hξ hh) hb g
  have k2 := keeps_back hL.fg hξ (mem_KAd.1 (inv_mem hk)).1
  rw [map_inv] at k2
  exact ⟨⟨_, back_mem_par hξ p.2⟩, back σ Y hξ k, ⟨fun w => back_comm hξ _ ((hb' w _).1 ((mem_KAd.1 hk).2 w)),
    keeps_back hL.fg hξ (mem_KAd.1 hk).1, k2⟩, map_mul _ _ _⟩
