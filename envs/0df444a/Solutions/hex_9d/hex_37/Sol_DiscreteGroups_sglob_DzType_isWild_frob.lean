-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.isWild_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:11:46.134019+00:00
-- url     : https://prove2.me/submissions/109424dc-bbbe-45e0-bc59-025d63ecc6a5

import Mathlib
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_14.hex_d8.Def_Development_DiscreteGroups_GlobalIrreducibility_DzTame
import Theorems.hex_5c.hex_85.Thm_DiscreteGroups_sglob_DzType_isWild_of_tameSym
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_15.hex_9b.Thm_ReciprocityTheory_Gal_Ine_le_Dec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne
set_option linter.all false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {A : ValuationSubring Ω}
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution {q : ℕ} {φ : G E Ω} (hφ : IsFrob A q φ) (s : Ine (F := E) A) :
    Formalism.MainNotions.BlochKatoReduction.IsWild A (((⟨φ * s * φ⁻¹, conj_mem_Ine hφ.1 s.2⟩ : Ine (F := E) A) * (s ^ q)⁻¹ :
      Ine (F := E) A) : G E Ω) := by
  refine isWild_of_tameSym fun x hx => ?_
  rw [map_mul, map_inv, map_pow, mul_inv_eq_one]
  ext
  show IsLocalRing.residue A ⟨(φ * (s : G E Ω) * φ⁻¹) x / x, _⟩ = (IsLocalRing.residue A ⟨(s : G E Ω) x / x, _⟩) ^ q
  rw [← map_pow]
  apply res_eq_of_cong
  show A.valuation ((φ * (s : G E Ω) * φ⁻¹) x / x - ((s : G E Ω) x / x) ^ q) < 1
  have hφD : φ ∈ Dec (F := E) A := hφ.1
  have hφiD : φ⁻¹ ∈ Dec (F := E) A := (Dec (F := E) A).inv_mem hφD
  set y := (φ⁻¹ : G E Ω) x with hy
  have hy0 : y ≠ 0 := (map_ne_zero _).mpr hx
  have hxy : x = φ y := by rw [hy, mul_inv_apply]
  have e1 : (φ * (s : G E Ω) * φ⁻¹) x / x = φ ((s : G E Ω) y / y) := by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← hy, map_div₀]
    conv_lhs => rw [show x = φ y from hxy]
  have hz : A.valuation ((s : G E Ω) y / y) ≤ 1 := (val_ratio (Ine_le_Dec A s.2) hy0).le
  have c1 : A.valuation (φ ((s : G E Ω) y / y) - ((s : G E Ω) y / y) ^ q) < 1 := hφ.2 _ hz
  have c2 : A.valuation ((s : G E Ω) y / y - (s : G E Ω) x / x) < 1 := ratio_cong s.2 hφiD hx
  have c3 := cong_pow hz (val_ratio (Ine_le_Dec A s.2) hx).le c2 q
  rw [e1]
  exact cong_trans c1 c3
end DiscreteGroups.sglob.DzType
