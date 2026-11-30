-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.AffPres.zero_bdIdeal_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:09:04.727354+00:00
-- url     : https://prove2.me/submissions/29a84d30-6e79-47a3-8894-1b19c95e7a2e

import Definitions.hex_6e.hex_2a.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_StalkLoc
import Definitions.hex_a0.hex_49.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IsOpenAlt
import Definitions.hex_18.hex_cd.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsMulMemOfAlgebraMapLocRingEqZero
import Definitions.hex_e5.hex_6c.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsBasicOpenCover
import Theorems.hex_bd.hex_20.Thm_ReciprocityTheory_AnForm_R_IrreducibleComponentPreimages_mem_zeroLocus_secHom_iff
import Theorems.hex_5c.hex_bf.Thm_ReciprocityTheory_AnForm_R_IrreducibleComponentPreimages_secHom_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace IrreducibleComponentPreimages
noncomputable section
variable {W : Scheme.{0}}
variable {s : W ⟶ Spec (.of ℂ)}
namespace ReciprocityTheory.AnForm.R
namespace AffPres
theorem _root_.solution [LocallyOfFiniteType s] (P : AffPres s) (Z : W.IdealSheafData)
    (x : W) (hx : x ∈ P.V) (hc : IsClosed ({x} : Set W)) :
    (∀ g ∈ P.bdIdeal Z, eval (P.coord x hx) g = 0) ↔ x ∈ (Z.support : Set W) := by
  change _ ↔ x ∈ Z.support
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := P.affOpen) hx, Scheme.mem_zeroLocus_iff]
  constructor
  · intro h f hf
    obtain ⟨g, rfl⟩ := secHom_surjective P f
    have hz := (mem_zeroLocus_secHom_iff P x hx hc g).2 (h g hf)
    exact (Scheme.mem_zeroLocus_iff W {P.secHom g} x).1 hz _ rfl
  · intro h g hg
    apply (mem_zeroLocus_secHom_iff P x hx hc g).1
    rw [Scheme.mem_zeroLocus_iff]
    rintro f rfl
    exact h _ hg
end AffPres
end ReciprocityTheory.AnForm.R
