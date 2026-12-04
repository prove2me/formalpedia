-- Prove2me | solution 1 for GlobalTheory.IntTerm.Transp.defLat_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:29:42.759463+00:00
-- url     : https://prove2.me/submissions/a387058a-9b55-4611-9aac-be67547c59bc

import Mathlib
import Definitions.hex_83.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MulVecMemLatMap
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Theorems.hex_07.hex_32.Thm_GlobalTheory_IntTerm_mem_defLat
import Theorems.hex_7f.hex_03.Thm_GlobalTheory_IntTerm_exists_UO
import Theorems.hex_7d.hex_d6.Thm_GlobalTheory_IntTerm_Unip_exists_UO
import Theorems.hex_4e.hex_e0.Thm_GlobalTheory_IntTerm_frameLat_isom
import Theorems.hex_c9.hex_24.Thm_GlobalTheory_IntTerm_frameLat_mul
import Theorems.hex_0a.hex_07.Thm_GlobalTheory_IntTerm_mulVec_mem_latMap
import Theorems.hex_dc.hex_cd.Thm_GlobalTheory_SgGlob_isUnit_det_of_isUn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E]
variable [NumberField E] {σ : E →+* E} {n r g : ℕ} {J s : Matrix (Fin n) (Fin n) E}
  {P P' A B C : Matrix (Fin n) (Fin (r + 1)) E} {u v : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
  {Λ Λ' Λ'' M : Submodule (𝓞 E) (Fin n → E)} {T T' : E}
namespace GlobalTheory.IntTerm
namespace Transp
theorem _root_.solution (hJ : IsUnit J.det) (hP : Free P) (h1 : PrimIn (frameLat P) Λ)
    (h2 : PrimIn (frameLat P) Λ') (h : Transp σ J P Λ A Λ' B) :
    ∃ s, IsUnit s.det ∧ latMap s Λ = Λ' ∧ latMap s (defLat g Λ P A) = defLat g Λ' P B := by
  obtain ⟨s, hs, rfl, u, hu, rfl⟩ := h
  obtain ⟨a, ha, e⟩ := exists_UO hP h1 h2 hs
  have hd := isUnit_det_of_isUn hJ hs.1
  have hsur := Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hd)
  refine ⟨s, hd, rfl, Submodule.ext (hsur.forall.2 fun x => ?_)⟩
  have k : frameLat P ⊔ frameLat (s * A * u) = latMap s (frameLat P ⊔ frameLat A) := by
    rw [frameLat_mul hu, frameLat_isom, latMap, latMap, Submodule.map_sup, ← latMap, ← latMap,
      ← frameLat_isom (P := P), e, frameLat_mul ha]
  rw [mulVec_mem_latMap hd, mem_defLat, mem_defLat, k, ← Matrix.mulVec_smul, mulVec_mem_latMap hd,
    mulVec_mem_latMap hd]
end Transp
end GlobalTheory.IntTerm
