-- Prove2me | solution 1 for GroundTheory.ProfCoh.eulerChar_shortExact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:19:06.124378+00:00
-- url     : https://prove2.me/submissions/5befa305-dd33-4f32-9beb-c6784e258b57

import Mathlib
import Definitions.hex_dc.hex_b2.Def_GroundTheory_ProfiniteCohomology_EulerCharDefs
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_68.hex_eb.Def_GroundTheory_ProfiniteCohomology_EulerChar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {P : ℕ → Prop}
variable {S : ShortComplex (Rep.{u} k G)} [IsDiscreteRep S.X₁] [IsDiscreteRep S.X₂]
  [IsDiscreteRep S.X₃]
namespace GroundTheory.ProfCoh
theorem _root_.solution (hP : ∀ m n, m ∣ n → P n → P m) (hG : HasFiniteCohomology k G P)
    (hS : S.ShortExact) [Finite S.X₂] (h₂ : P (Nat.card S.X₂)) :
    eulerChar S.X₂ = eulerChar S.X₁ * eulerChar S.X₃ := by
  have hinj : Function.Injective S.f.hom := (Rep.mono_iff_injective _).1 hS.mono_f
  have hsurj : Function.Surjective S.g.hom := (Rep.epi_iff_surjective _).1 hS.epi_g
  have : Finite S.X₁ := Finite.of_injective _ hinj
  have : Finite S.X₃ := Finite.of_surjective _ hsurj
  have h₁ : P (Nat.card S.X₁) :=
    hP _ _ (AddSubgroup.card_dvd_of_injective S.f.hom.toLinearMap.toAddMonoidHom hinj) h₂
  have h₃ : P (Nat.card S.X₃) := by
    refine hP _ _ ⟨Nat.card (LinearMap.ker S.g.hom.toLinearMap), ?_⟩ h₂
    rw [card_eq_card_ker_mul_card_range S.g.hom.toLinearMap,
      LinearMap.range_eq_top.2 hsurj, mul_comm]
    congr 1
    exact Nat.card_congr (Submodule.topEquiv).toEquiv
  exact eulerChar_shortExact_of_mem hG hS h₁ h₂ h₃
end GroundTheory.ProfCoh
