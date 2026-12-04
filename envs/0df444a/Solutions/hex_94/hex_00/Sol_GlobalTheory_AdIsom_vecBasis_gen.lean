-- Prove2me | solution 1 for GlobalTheory.AdIsom.vecBasis_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:16:43.825748+00:00
-- url     : https://prove2.me/submissions/4261e8c2-4fb3-42bc-832d-7f207ceb51e5

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_94.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGLOfIsVecBasisAt
import Theorems.hex_cc.hex_87.Thm_GlobalTheory_AdIsom_basis_gen
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_18.hex_3e.Thm_GlobalTheory_AdelicOrthFrame_one_entry_mem
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_ae.hex_19.Thm_GlobalTheory_StdFrames_one_entry_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev Formalism.IndefR.Links
open Formalism.IndefR.Datum (IsSelfDualC)
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.AdIsom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents
open GlobalTheory.StdFrames hiding OA
open GlobalTheory.IdemSupport (cP cO)
open GlobalTheory.NormSum.AdLattice (lat)
variable {D : D7}
open Formalism.UG
variable {A : Type} [CommRing A]
namespace GlobalTheory.AdIsom
theorem _root_.solution (S : Subring A) {n : ℕ} {e : A} (he : e * e = e) (heS : e ∈ S) (β : GL (Fin n) A)
    (B : Matrix (Fin n) (Fin n) A)
    (h : ∀ y, ((∀ i, ((β⁻¹).val *ᵥ y) i ∈ S) ∧ e • y = y) → ∃ c : Fin n → S, y = B *ᵥ fun i => (c i : A)) :
    ∃ C, B * C = e • (1 : Matrix (Fin n) (Fin n) A) := by
  choose c hc using fun j => h _ ((basis_gen S he heS β _).2
    ⟨fun i => ⟨(1 : Matrix (Fin n) (Fin n) A) i j, one_entry_mem S i j⟩, rfl⟩)
  refine ⟨(Matrix.of fun i j => (c j i : A)) * (β⁻¹).val, ?_⟩
  have : B * (Matrix.of fun i j => (c j i : A)) = e • β.val * 1 := by
    ext i j
    exact (congrFun (hc j) i).symm
  rw [← Matrix.mul_assoc, this, Matrix.mul_one, Matrix.smul_mul, Units.mul_inv]
end GlobalTheory.AdIsom
