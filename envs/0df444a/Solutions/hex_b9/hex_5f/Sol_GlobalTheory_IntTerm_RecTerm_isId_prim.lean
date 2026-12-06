-- Prove2me | solution 1 for GlobalTheory.IntTerm.RecTerm.isId_prim
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:25:53.015797+00:00
-- url     : https://prove2.me/submissions/65453b15-ac5f-4be8-ac15-047fa48d831a

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Theorems.hex_44.hex_e5.Thm_GlobalTheory_IntTerm_RecTerm_GF_eq_zero_iff
import Theorems.hex_01.hex_76.Thm_GlobalTheory_IntTerm_RecTerm_Gq_ptOf_ne_zero_iff
import Theorems.hex_92.hex_f9.Thm_GlobalTheory_IntTerm_RecTerm_isId_props
import Theorems.hex_7d.hex_d6.Thm_GlobalTheory_IntTerm_Unip_exists_UO
import Theorems.hex_c9.hex_24.Thm_GlobalTheory_IntTerm_frameLat_mul
import Theorems.hex_e2.hex_f7.Thm_GlobalTheory_IntTerm_isFrame_recFrame
import Theorems.hex_07.hex_32.Thm_GlobalTheory_IntTerm_mem_defLat
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
namespace GlobalTheory.IntTerm
section Basic
variable {E : Type} [Field E] [NumberField E] {σ : E →+* E} {n r g : ℕ} {J : Matrix (Fin n) (Fin n) E}
  {T T' : E} {P A B : Matrix (Fin n) (Fin (r + 1)) E} {Λ : Submodule (𝓞 E) (Fin n → E)}
namespace Term
variable (t : Term σ J T' g P)
variable {t}
variable (t)
end Term
end Basic
end GlobalTheory.IntTerm
end
end
section
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
namespace GlobalTheory.IntTerm
section Basic
variable {E : Type} [Field E] [NumberField E] {σ : E →+* E} {n r g : ℕ} {J : Matrix (Fin n) (Fin n) E}
  {T T' : E} {P A B : Matrix (Fin n) (Fin (r + 1)) E} {Λ : Submodule (𝓞 E) (Fin n → E)}
namespace Term
variable (t : Term σ J T' g P)
end Term
end Basic
end GlobalTheory.IntTerm
end
end
section
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
namespace GlobalTheory.IntTerm
section Basic
variable {E : Type} [Field E] [NumberField E] {σ : E →+* E} {n r g : ℕ} {J : Matrix (Fin n) (Fin n) E}
  {T T' : E} {P A B : Matrix (Fin n) (Fin (r + 1)) E} {Λ : Submodule (𝓞 E) (Fin n → E)}
end Basic
end GlobalTheory.IntTerm
end
end
section
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
namespace GlobalTheory.IntTerm
section Basic
variable {E : Type} [Field E] [NumberField E] {σ : E →+* E} {n r g : ℕ} {J : Matrix (Fin n) (Fin n) E}
  {T T' : E} {P A B : Matrix (Fin n) (Fin (r + 1)) E} {Λ : Submodule (𝓞 E) (Fin n → E)}
namespace Term
variable (t : Term σ J T' g P)
end Term
end Basic
end GlobalTheory.IntTerm
end
end
section
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
namespace GlobalTheory.IntTerm
section Basic
variable {E : Type} [Field E] [NumberField E] {σ : E →+* E} {n r g : ℕ} {J : Matrix (Fin n) (Fin n) E}
  {T T' : E} {P A B : Matrix (Fin n) (Fin (r + 1)) E} {Λ : Submodule (𝓞 E) (Fin n → E)}
namespace Term
variable (t : Term σ J T' g P)
variable {t}
variable (t)
end Term
end Basic
end GlobalTheory.IntTerm
end
end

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
open Formalism.BasicNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D} {u u' : D.what₂.Word}
theorem solution (t : RecTerm D u u') (h : t.isId) : t.prim ∧
    Gq (starRingEnd D.host.E) ((D.mem u).A.T : D.host.E) ((D.mem u').A.T : D.host.E)
      (Formalism.MainNotions.S.ptMat t.ptOf) = 0 := by
  exact ⟨(t.isId_props.2.1.2 (t.isId_props.1.1 h)).prim (isFrame_recFrame D u), by_contra fun k =>
    (t.Gq_ptOf_ne_zero_iff.1 k).1 (t.GF_eq_zero_iff.1 (t.isId_props.2.2 h).2)⟩
