-- Prove2me | solution 1 for UpperTheory.V.Two.shaTwo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:58:23.778764+00:00
-- url     : https://prove2.me/submissions/598f106f-2624-46ce-82ce-9f9600ce0663

import Definitions.hex_bc.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes
import Definitions.hex_0c.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_KerTwo
import Definitions.hex_80.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ShaLenEq
import Definitions.hex_79.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_LenLeAdd
import Definitions.hex_41.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ContTw
import Definitions.hex_8e.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_ShaLenEqShaInv
import Definitions.hex_92.hex_fb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ShaTwo
import Theorems.hex_1a.hex_d4.Thm_Formalism_GaloisCohomology_ldata_nonempty
import Theorems.hex_29.hex_ed.Thm_UpperTheory_V_Base_contTw
import Theorems.hex_d7.hex_39.Thm_UpperTheory_V_Base_selUp
import Theorems.hex_0a.hex_65.Thm_UpperTheory_V_Base_shaLenEq
import Theorems.hex_3b.hex_e8.Thm_UpperTheory_V_LDataCardLeFinrank_contTw
import Theorems.hex_0b.hex_5f.Thm_UpperTheory_V_LDataCardLeFinrank_shaLen_eq_shaInv
import Theorems.hex_a0.hex_76.Thm_UpperTheory_V_Two_kerTwo


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Two
open scoped Pointwise
namespace UpperTheory.V.Two
theorem _root_.solution :
    ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (E E' : Type) [Field E] [NumberField E] [Algebra E Ω] [Field E'] [NumberField E'] [Algebra E' Ω] (e : ℤ), galOf ℚ E' Ω ≤ galOf ℚ E Ω → (galOf ℚ E' Ω).relIndex (galOf ℚ E Ω) ∣ 2 → shaInv E 2 e ≤ 1 + shaInv E' 2 e := by
  intro Ω _ _ _ E E' _ _ _ _ _ _ e hle hidx
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  haveI : IsAlgClosure E Ω := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) E⟩
  haveI : IsAlgClosure E' Ω := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) E'⟩
  obtain ⟨D⟩ := ldata_nonempty (F := E) (Ω := Ω) 2
  obtain ⟨D'⟩ := ldata_nonempty (F := E') (Ω := Ω) 2
  have h1 := (shaLenEq ℚ E Ω 2 D e).1
  have h2 := (shaLenEq ℚ E' Ω 2 D' e).1
  rw [shaLen_eq_shaInv] at h1 h2
  have hsel := (selUp ℤ_[2] (G ℚ Ω) (QZ 2) (qzG ℚ Ω 2 e) _ _ hle (shaFam ℚ Ω 2)
    (conjStable_shaFam ℚ Ω 2)).1
  have hker := kerTwo (G ℚ Ω) (qzG ℚ Ω 2 e) _ _ hle ((Base.contTw ℚ Ω 2).2.1 e) hidx
  rw [h1, h2]
  calc _ ≤ _ := hsel
    _ ≤ _ := add_le_add_right hker _
    _ = _ := add_comm _ _
end UpperTheory.V.Two
