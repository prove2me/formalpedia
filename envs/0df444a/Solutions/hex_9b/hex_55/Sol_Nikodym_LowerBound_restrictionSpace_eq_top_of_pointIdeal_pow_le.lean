-- Prove2me | solution 1 for Nikodym.LowerBound.restrictionSpace_eq_top_of_pointIdeal_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:13:22.033171+00:00
-- url     : https://prove2.me/submissions/7de243db-9a9b-4e83-ab4b-ad859955c416

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
import Theorems.hex_9b.hex_b2.Thm_Nikodym_LowerBound_totalDegree_translate_le
import Theorems.hex_2b.hex_fa.Thm_Nikodym_LowerBound_mem_restrictTotalDegree_iff
import Theorems.hex_8c.hex_ac.Thm_Nikodym_LowerBound_mem_restrictionSpace_mk


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K K') :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K')
namespace Nikodym.LowerBound
theorem _root_.solution {J : Ideal (MvPolynomial (Fin d) K)}
    {x : Fin d → K} {r : ℕ} (hJ : pointIdeal x ^ r ≤ J) :
    restrictionSpace J (r - 1) = ⊤ := by
  rw [eq_top_iff]
  rintro v -
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective v
  set J' := J.comap (translate x : MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K) with hJ'
  have hJ'r : idealOfVars (Fin d) K ^ r ≤ J' := by
    rw [hJ', ← Ideal.map_le_iff_le_comap, ← pointIdeal_pow_eq_map]
    exact hJ
  have hmem : Ideal.Quotient.mk J' ((translate x).symm f) ∈
      (restrictTotalDegree (Fin d) K (r - 1)).map (Ideal.Quotient.mkₐ K J').toLinearMap := by
    rw [map_restrictTotalDegree_eq_top_of_pow_idealOfVars_le hJ'r]
    trivial
  obtain ⟨g, hg, hgf⟩ := Submodule.mem_map.mp hmem
  have h1 : Ideal.Quotient.mk J' ((translate x).symm f) = Ideal.Quotient.mk J' g := hgf.symm
  have h2 : (translate x).symm f - g ∈ J' := Ideal.Quotient.eq.mp h1
  rw [hJ', Ideal.mem_comap, RingHom.coe_coe, map_sub, AlgEquiv.apply_symm_apply] at h2
  rw [Ideal.Quotient.eq.mpr h2]
  exact mem_restrictionSpace_mk
    ((totalDegree_translate_le x g).trans (mem_restrictTotalDegree_iff.mp hg))
end Nikodym.LowerBound
