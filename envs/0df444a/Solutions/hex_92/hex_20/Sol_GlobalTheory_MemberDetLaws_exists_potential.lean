-- Prove2me | solution 1 for GlobalTheory.MemberDetLaws.exists_potential
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:55:31.981583+00:00
-- url     : https://prove2.me/submissions/50625072-20d3-450a-ad6a-e47cefc5ad42

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_9b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryLatticeStabilizerDetRoot
import Definitions.hex_92.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowEqOneOfUnitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.L2.DIV
open GlobalTheory GlobalTheory.MemberDetLaws
namespace GlobalTheory.MemberDetLaws
theorem _root_.solution {G M X A : Type} [Group G] [CommGroup A] (act : G → M → M)
    (act_one : ∀ m, act 1 m = m) (act_mul : ∀ g h m, act (g * h) m = act g (act h m))
    (v : X → M) (χ : G →* A)
    (hχ : ∀ (x : X) (g : G), v x = act g (v x) → χ g = 1) :
    ∃ φ : X → A, ∀ (x y : X) (g : G), v y = act g (v x) → φ y = χ g * φ x := by
  classical
  let s : Setoid X :=
    { r := fun x y => ∃ g : G, v y = act g (v x)
      iseqv :=
        { refl := fun x => ⟨1, (act_one _).symm⟩
          symm := fun {x y} ⟨g, hg⟩ => ⟨g⁻¹, by rw [hg, ← act_mul, inv_mul_cancel, act_one]⟩
          trans := fun {x y z} ⟨g, hg⟩ ⟨h, hh⟩ => ⟨h * g, by rw [hh, hg, act_mul]⟩ } }
  have hb : ∀ x : X, ∃ g : G, v x = act g (v (Quotient.mk s x).out) := fun x =>
    Quotient.mk_out (s := s) x
  choose c hc using hb
  refine ⟨fun x => χ (c x), fun x y g hg => ?_⟩
  have hq : Quotient.mk s x = Quotient.mk s y := Quotient.sound ⟨g, hg⟩
  have hx := hc x
  have hy := hc y
  rw [← hq] at hy
  have h1 : χ ((c y)⁻¹ * (g * c x)) = 1 := by
    apply hχ (Quotient.mk s x).out
    rw [act_mul, act_mul, ← hx, ← hg, hy, ← act_mul, inv_mul_cancel, act_one]
  rw [map_mul, map_mul, map_inv, inv_mul_eq_one] at h1
  exact h1
end GlobalTheory.MemberDetLaws
