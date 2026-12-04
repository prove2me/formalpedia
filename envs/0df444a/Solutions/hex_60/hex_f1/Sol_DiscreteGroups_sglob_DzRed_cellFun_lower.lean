-- Prove2me | solution 1 for DiscreteGroups.sglob.DzRed.cellFun_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:16:52.250618+00:00
-- url     : https://prove2.me/submissions/256ddec7-4a8c-489b-9a38-45b05b0b4e80

import Mathlib
import Definitions.hex_2c.hex_2e.Def_Development_DiscreteGroups_GlobalIrreducibility_SuppConst
import Definitions.hex_6d.hex_5f.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedMat
import Definitions.hex_66.hex_57.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedLift
import Theorems.hex_a1.hex_11.Thm_DiscreteGroups_sglob_DzRed_rep_mul_apply
import Theorems.hex_b8.hex_b0.Thm_DiscreteGroups_sglob_DzRed_cellFun_eq
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.GLp GlobalTheory.GLq GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Whittaker GroundTheory.Automorphic
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzRed
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {g : ℕ} [Fact g.Prime]
  (i : ℚ_[g] ≃+* w.adicCompletion E) (hi : Continuous i)
  {ψ₀ : AddChar (ZMod g) Circle} {ψ : AddChar (w.adicCompletion E) Circle}
namespace DiscreteGroups.sglob.DzRed
theorem _root_.solution {m : ℕ} {V' : Type} [AddCommGroup V'] [Module ℂ V']
    (ρ₀ : Representation ℂ (GL (Fin m) (w.adicCompletion E)) V') (l' : Module.Dual ℂ V') (v' : V')
    (hv' : ∀ x : GL (Fin m) ℤ_[g], (∀ a b : Fin m, a < b → (red g m x : Mt g m) a b = 0) →
      ρ₀ (Matrix.GeneralLinearGroup.map i.toRingHom (inc g m x)) v' = v')
    (s : Gn g m → GL (Fin m) ℤ_[g]) (hs : ∀ κ, red g m (s κ) = κ) (x b : Gn g m)
    (hb : ∀ a c : Fin m, a < c → (b : Mt g m) a c = 0) :
    cellFun i ρ₀ l' v' s (x * b) = cellFun i ρ₀ l' v' s x := by
  rw [show x * b = red g m (s x * s b) by rw [map_mul, hs, hs], cellFun_eq i ρ₀ l' v' hv' s hs,
    map_mul (inc g m), map_mul (Matrix.GeneralLinearGroup.map i.toRingHom), rep_mul_apply, hv' (s b) (by rw [hs]; exact hb)]
  rfl
end DiscreteGroups.sglob.DzRed
