-- Prove2me | solution 1 for GlobalTheory.IntTerm.RecTerm.isId_props
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:19:40.351473+00:00
-- url     : https://prove2.me/submissions/a5870088-4315-47c2-8c18-55625ad7f0f0

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Theorems.hex_b3.hex_09.Thm_GlobalTheory_IntTerm_Move_transp
import Theorems.hex_44.hex_e5.Thm_GlobalTheory_IntTerm_RecTerm_GF_eq_zero_iff
import Theorems.hex_c5.hex_e6.Thm_GlobalTheory_IntTerm_Term_inS_props
import Theorems.hex_cc.hex_df.Thm_GlobalTheory_IntTerm_Term_inS_iff_FeqF
import Theorems.hex_82.hex_f2.Thm_GlobalTheory_IntTerm_Term_mk_eq_mk
import Theorems.hex_d8.hex_72.Thm_GlobalTheory_IntTerm_Term_mk_fr
import Theorems.hex_a9.hex_03.Thm_GlobalTheory_IntTerm_Transp_unip_iff
import Theorems.hex_87.hex_4e.Thm_GlobalTheory_IntTerm_Unip_norm_eq
import Theorems.hex_e2.hex_f7.Thm_GlobalTheory_IntTerm_isFrame_recFrame
import Theorems.hex_b1.hex_c2.Thm_GlobalTheory_IntTerm_isHermU_gram
import Theorems.hex_c7.hex_79.Thm_GlobalTheory_IntTerm_move_equivalence
import Theorems.hex_1e.hex_1c.Thm_GlobalTheory_IntTerm_tower_admissible_self
import Theorems.hex_c1.hex_5e.Thm_GlobalTheory_IntTerm_up_one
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
theorem isId_iff_FeqF (hJ : IsUnit J.det) (hP : IsFrame σ J T P) : t.isId ↔ t.FeqF := by
  constructor
  · rintro ⟨h, e⟩
    exact (move_equivalence hJ).symm ((mk_eq_mk hJ t.col t.adm h).1 (t.mk_fr.trans e))
  · intro h
    have k : Unip P t.fr := (Transp.unip_iff hJ (Move.transp hP h)).2 ⟨1, up_one, by simp⟩
    obtain rfl := k.norm_eq hP t.adm.1.1
    exact ⟨tower_admissible_self ⟨hP, t.lat_mem.2⟩,
      t.mk_fr.symm.trans ((mk_eq_mk hJ t.col t.adm _).2 ((move_equivalence hJ).symm h))⟩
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
theorem solution (t : RecTerm D u u') :
    (t.isId ↔ t.FeqF) ∧ (t.inS ↔ t.FeqF) ∧ (t.isId → t.relevant ∧ t.GF D.host.F = 0) := by
  have hJ := (isHermU_gram (D.sp.Y 0)).2
  have h1 := t.isId_iff_FeqF hJ (isFrame_recFrame D u)
  have h2 := t.inS_iff_FeqF hJ (isFrame_recFrame D u)
  refine ⟨h1, h2, fun h => ?_⟩
  have := (h2.2 (h1.1 h)).props (isFrame_recFrame D u) (map_natCast _ _)
  exact ⟨this.2.1, t.GF_eq_zero_iff.2 this.2.2.1⟩
