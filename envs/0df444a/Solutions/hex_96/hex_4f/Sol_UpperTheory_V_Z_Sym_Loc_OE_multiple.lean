-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.OE.multiple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:28:31.82413+00:00
-- url     : https://prove2.me/submissions/4fd6d312-9144-48bf-8588-8867933cf000

import Definitions.hex_d2.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_NormEx
import Definitions.hex_18.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_Descent
import Definitions.hex_90.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IsFixMapIff
import Definitions.hex_39.hex_da.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_BilinearSmul_BSmulRight
import Theorems.hex_d3.hex_67.Thm_UpperTheory_V_Z_Sym_Loc_descent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.OE
open IsLocalRing QuadraticAlgebra Matrix UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ : K}
namespace UpperTheory.V.Z.Sym.Loc.OE
theorem _root_.solution (L : IsLoc O Δ) {I : Type} (t : Finset I) (f : I → Lsq K Δ) : ∃ a : O, a ≠ 0 ∧ ∀ i ∈ t, IsInt O (a • f i) := by
  obtain ⟨u, s, hs0, hΔ⟩ := L.even
  have hs2 : Δ * s⁻¹ ^ 2 = algebraMap O K ↑u := by
    rw [hΔ]
    field_simp
  have hdes := descent O K Δ L s⁻¹ u hs2
  haveI := L.frac
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors O)
    (t ×ˢ (Finset.univ : Finset Bool)) (fun p : I × Bool => if p.2 then (f p.1).im * s else (f p.1).re)
  refine ⟨b, nonZeroDivisors.coe_ne_zero b, fun i hi => ?_⟩
  refine (hdes _).1.2 ⟨?_, ?_⟩
  · obtain ⟨r, hr⟩ := hb (i, false) (Finset.mem_product.2 ⟨hi, Finset.mem_univ _⟩)
    refine ⟨r, ?_⟩
    simp only [Bool.false_eq_true, if_false] at hr
    rw [re_smul]
    exact hr
  · obtain ⟨r, hr⟩ := hb (i, true) (Finset.mem_product.2 ⟨hi, Finset.mem_univ _⟩)
    refine ⟨r, ?_⟩
    simp only [if_true] at hr
    rw [im_smul]
    change algebraMap O K r = (b : O) • ((f i).im * s) at hr
    rw [hr, Algebra.smul_def, Algebra.smul_def]
    field_simp
end UpperTheory.V.Z.Sym.Loc.OE
