-- Prove2me | solution 1 for Formalism.L2.Col.host_quad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:28:28.76387+00:00
-- url     : https://prove2.me/submissions/576ddbb2-bd46-4ddd-a91e-dd18a31d07ec

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_99.hex_af.Def_Formalism_LocalToGlobal_Divisibility_CoeffLemmas
import Definitions.hex_f5.hex_58.Def_Formalism_LocalToGlobal_UnitaryNorms_RealPl
import Definitions.hex_d8.hex_ad.Def_Formalism_LocalToGlobal_UnitaryNorms_ExistsCycAct
import Definitions.hex_c1.hex_75.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Inertia
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_9a.hex_75.Def_Formalism_LocalToGlobal_Columns_BaseHost
import Theorems.hex_a2.hex_25.Thm_Formalism_L2_Col_finrank_EQ
import Theorems.hex_83.hex_c1.Thm_Formalism_L2_Col_hemb_val
import Theorems.hex_de.hex_ab.Thm_Formalism_BasicNotions_factCardPsi
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV Formalism.FrobeniusOrbits
variable {R : Ranks} {H : Formalism.BasicNotions.Host R} (T : Frame H)
variable (ι : Qb →+* ℂ) (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL] (hE : H.EQ ≤ LL)
include T
namespace Formalism.L2.Col
theorem _root_.solution : Module.finrank ℚ (hostFields H.toHostRaw ι LL hE).Kq = 2 := by
  classical
  let φ : R.GG ≃* (H.EQ ≃ₐ[ℚ] H.EQ) :=
    (H.gal).symm.trans (AlgEquiv.autCongr T.iso)
  have hφ : ∀ (g : R.GG) (y : H.EQ), ((φ g y : H.EQ) : Qb) = T.sQ g y := fun g y => rfl
  let P : Subgroup (H.EQ ≃ₐ[ℚ] H.EQ) := (R.Psi).map φ.toMonoidHom
  have hcard : Nat.card P = 2 * R.ord := by
    rw [Subgroup.card_map_of_injective φ.injective, (factCardPsi R H).1]
    rfl
  have hfix : ∀ y : H.EQ, y ∈ fixedField P ↔ y ∈ (hostFields H.toHostRaw ι LL hE).Kq := by
    intro y
    rw [mem_fixedField_iff]
    constructor
    · intro h
      have key : ∀ g : R.Psi, T.sQ (g : R.GG) y = y := fun g => by
        rw [← hφ, h (φ g) ⟨g, g.2, rfl⟩]
      intro (g : R.Psi) (g' : R.Psi)
      apply CoF.val_injective ι LL
      exact (hemb_val T ι LL hE g y).trans ((key g).trans ((key g').symm.trans (hemb_val T ι LL hE g' y).symm))
    · rintro h _ ⟨g, hg, rfl⟩
      have h1 := congrArg (CoF.val ι LL) (h (⟨g, hg⟩ : R.Psi) (1 : R.Psi))
      have h2 : T.sQ g y = T.sQ 1 y := (hemb_val T ι LL hE g y).symm.trans (h1.trans (hemb_val T ι LL hE 1 y))
      apply Subtype.ext
      show ((φ g y : H.EQ) : Qb) = y
      rw [hφ, h2, ← hφ, map_one]
      rfl
  have h1 : Module.finrank (fixedField P) H.EQ = Nat.card P := finrank_fixedField_eq_card P
  have h2 := Module.finrank_mul_finrank ℚ (fixedField P) H.EQ
  rw [h1, hcard, finrank_EQ T, show 4 * R.ord = 2 * R.ord * 2 by ring, mul_comm] at h2
  have h3 : Module.finrank ℚ (fixedField P) = 2 := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos two_pos R.ord_pos) h2
  let f : fixedField P →+* (hostFields H.toHostRaw ι LL hE).Kq :=
    ((fixedField P).val.toRingHom).codRestrict (hostFields H.toHostRaw ι LL hE).Kq (fun x => (hfix x).1 x.2)
  have hsurj : Function.Surjective f := fun y => ⟨⟨y.1, (hfix y.1).2 y.2⟩, rfl⟩
  let a : fixedField P ≃ₐ[ℚ] (hostFields H.toHostRaw ι LL hE).Kq :=
    AlgEquiv.ofBijective (RingHom.toRatAlgHom f) ⟨f.injective, hsurj⟩
  rw [← a.toLinearEquiv.finrank_eq]
  exact h3
end Formalism.L2.Col
