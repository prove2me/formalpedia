-- Prove2me | solution 1 for GlobalTheory.SelTwistLe.nlen_le_lenN
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:04:57.904525+00:00
-- url     : https://prove2.me/submissions/148a7f37-1ef5-4667-a2b8-7e15c6a10093

import Mathlib
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_c8.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsUnitReprOne
import Definitions.hex_a4.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationLtOneIff
import Definitions.hex_7d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalCoefficientChangeCompare
import Definitions.hex_5a.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthQuotientMaximalIdealPowSmulTop
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NlenLeLenN
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
open Pointwise
namespace GlobalTheory
section DVR
open IsDiscreteValuationRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
private theorem portHelper1902e158c5f6 (a : R) :
    Module.length R (R ⧸ Ideal.span {a}) = addVal R a := Ring.ord_eq_addVal a
end DVR
end GlobalTheory
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.PtCore
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions GlobalTheory.SelBaseChange GlobalTheory.BlochKatoBaseChangeLe
open scoped ENNReal
open GlobalTheory GlobalTheory.SelTwistLe

theorem solution {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (l : ℕ)
    (A A' : Type) [AddCommGroup A] [Module O A] [AddCommGroup A'] [Module O A']
    (h : Module.length O A ≤ Module.length O A') :
    (BlochKatoReduction.Gen.lenN O l A' ≠ ⊤ → nlen (O := O) l A ≠ ⊤) ∧
      ∀ q : ℚ, nlen (O := O) l A = (q : WithTop ℚ) → ENNReal.ofReal (q : ℝ) ≤ BlochKatoReduction.Gen.lenN O l A' := by
  unfold BlochKatoReduction.Gen.lenN nlen
  constructor
  · intro h1
    have h2 : Module.length O A ≠ ⊤ := fun h3 => h1 (by
      rw [(top_le_iff.1 (h3 ▸ h) : Module.length O A' = ⊤), ENat.toENNReal_top, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top _)])
    rw [if_neg h2]
    exact WithTop.coe_ne_top
  · intro q hq
    split_ifs at hq with h2
    · exact absurd hq WithTop.top_ne_coe
    · rw [← WithTop.coe_injective hq, lenUnit, GlobalTheory.portHelper1902e158c5f6]
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h2
      rw [← hn] at h ⊢
      generalize (IsDiscreteValuationRing.addVal O (l : O)).toNat = a
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp
      · rw [ENat.toNat_coe, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
          ENNReal.ofReal_div_of_pos (by exact_mod_cast ha), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
        exact ENNReal.div_le_div_right (by simpa using ENat.toENNReal_le.2 h) _
