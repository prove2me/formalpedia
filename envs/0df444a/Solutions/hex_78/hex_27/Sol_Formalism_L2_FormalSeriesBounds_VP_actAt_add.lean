-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.actAt_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:41:10.981401+00:00
-- url     : https://prove2.me/submissions/493eeb6f-8bd9-4d4b-b867-c1b17c4f1ca6

import Definitions.hex_87.hex_59.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantCoeffTripleSubstitution
import Definitions.hex_e9.hex_12.Def_Formalism_LocalToGlobal_CharacterGerms_TripleSubstSecondCoordinate
import Theorems.hex_ff.hex_a4.Thm_Formalism_BaseCaseIdentities_HasWt_zero
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_f4.hex_82.Thm_Formalism_L2_FormalSeriesBounds_InL_zero
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_fa.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_Van_const
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
namespace VP
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {τ τ' : Type}
private theorem hasSubst_of_Z0 {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ C}
    (ha : ∀ s, MvPowerSeries.constantCoeff (a s) = 0) : MvPowerSeries.HasSubst a := by
  first
  | exact MvPowerSeries.hasSubst_of_constantCoeff_zero ha
  | exact ⟨fun s => by rw [ha s]; exact IsNilpotent.zero, fun d => Set.toFinite _⟩
variable (Y : FBChart C V O dd)
section Subst
variable [Finite τ] {A : τ → MvPowerSeries τ' C} (hA : ∀ s, MvPowerSeries.constantCoeff (A s) = 0)
  {u v : Fin dd → MvPowerSeries τ C} (hu : ∀ i, MvPowerSeries.constantCoeff (u i) = 0)
  (hv : ∀ i, MvPowerSeries.constantCoeff (v i) = 0)
end Subst
section Three
variable {a b c : Fin dd → MvPowerSeries τ C} (ha : ∀ i, MvPowerSeries.constantCoeff (a i) = 0)
  (hb : ∀ i, MvPowerSeries.constantCoeff (b i) = 0) (hc : ∀ i, MvPowerSeries.constantCoeff (c i) = 0)
include ha hb hc
end Three
end VP
end Formalism.L2.FormalSeriesBounds
end
end

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VP
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {τ τ' : Type}
variable (Y : FBChart C V O dd)
namespace Formalism.L2.FormalSeriesBounds.VP
theorem _root_.solution (x y : O) {a : Fin dd → MvPowerSeries τ C} (ha : ∀ i, MvPowerSeries.constantCoeff (a i) = 0) :
    actAt Y (x + y) a = addAt Y (actAt Y x a) (actAt Y y a) := by
  funext i
  show MvPowerSeries.subst (fun q : Fin 1 × Fin dd => a q.2) (Y.B.A.act (x + y) i) =
    MvPowerSeries.subst (P2 (actAt Y x a) (actAt Y y a)) (Y.B.G.F i)
  rw [Y.B.A.add_act]
  show MvPowerSeries.subst (fun q : Fin 1 × Fin dd => a q.2)
      (MvPowerSeries.subst (fun p : Fin 2 × Fin dd => (![Y.B.A.act x, Y.B.A.act y] : Fin 2 → Pt C 1 dd) p.1 p.2)
        (Y.B.G.F i)) = _
  have hcc : ∀ p : Fin 2 × Fin dd,
      MvPowerSeries.constantCoeff ((![Y.B.A.act x, Y.B.A.act y] : Fin 2 → Pt C 1 dd) p.1 p.2) = 0 := by
    intro p
    rcases p with ⟨j, l⟩
    fin_cases j
    · exact Y.B.A.const _ _
    · exact Y.B.A.const _ _
  rw [MvPowerSeries.subst_comp_subst_apply (hasSubst_of_Z0 hcc) (hasSubst_of_Z0 (a := fun q : Fin 1 × Fin dd => a q.2) fun q => ha q.2)]
  congr 1
  funext q
  rcases q with ⟨j, l⟩
  fin_cases j
  · first | rfl | simp [P2, actAt]
  · first | rfl | simp [P2, actAt]
end Formalism.L2.FormalSeriesBounds.VP
