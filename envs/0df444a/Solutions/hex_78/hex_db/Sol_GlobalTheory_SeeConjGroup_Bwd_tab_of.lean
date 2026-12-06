-- Prove2me | solution 1 for GlobalTheory.SeeConjGroup.Bwd.tab_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:24:01.620887+00:00
-- url     : https://prove2.me/submissions/e4ff42e3-98b7-4f70-ab46-e3a3de32cb03

import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiagGLConjApply
import Definitions.hex_c9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelPlacesNotIsConjPlaceRealDat
import Definitions.hex_1d.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_36.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BSlotD
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NatCastKPZero
import Definitions.hex_f1.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianFormDualFlagEqReducedFrameCoordinatesStatement
import Definitions.hex_58.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemSpanAddSmulLatticeOfFrameCoeffsZmodStatement
import Definitions.hex_49.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ResidueCoordinatesInFrameLinearStabiliserStatement
import Definitions.hex_bf.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalFrameHermitianIdeal
import Theorems.hex_38.hex_cf.Thm_GlobalTheory_SeeConjGroup_Bwd_tab_true
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
open GlobalTheory.SeeConjGroup Formalism.L2.SG.HidaSetting
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.SeeConjGroup GlobalTheory.SeeConjGroup.Bwd
open Formalism.L2.SG.Pf.BunEx.Unip Formalism.L2.SG.Pf.unitaryCongruence
variable {M : Type} [Zero M] [Neg M] {ρ k : ℕ}
theorem solution (P : M → M → Prop) (e f : Fin ρ → M) (b bd : Fin k → M) (z : M) (S : Set M) {n : ℕ}
    (hn : n = 2 * ρ + k + 1) (w : Bool) (he : ∀ a, e a ∈ S) (hb : ∀ i, b i ∈ S ∧ bd i ∈ S) (hzS : z ∈ S)
    (hc : ∀ p q : Fin n, (q.1 ≤ p.1 ∨ (ρ ≤ p.1 ∧ p.1 < ρ + k ∧ q.1 = ρ + k)) →
      P (flagV ρ k n f e (dualOrRevBasis w b bd) (-z) p) (flagV ρ k n e f (basisOrRevDual w b bd) z q))
    (hz : ∀ s, P (-z) s → P z s) (hF : ∀ i, ∀ s ∈ S, P ((if w then b else bd) i) s)
    (hV : ∀ i, ∀ t ∈ S, P t ((if w then bd else b) i)) : Tab P e f b bd z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := tab_true P e f _ _ z hn hc hz
  cases w
  · have hF' : ∀ i, ∀ s ∈ S, P (bd i) s := hF
    have hV' : ∀ i, ∀ t ∈ S, P t (b i) := hV
    have h4' : ∀ a i, P (b (Fin.rev i)) (e a) ∧ P (e a) (bd (Fin.rev i)) := h4
    have h6' : ∀ i, P (b (Fin.rev i)) z ∧ P z (bd (Fin.rev i)) := h6
    have h7' : ∀ i j : Fin k, i.1 ≤ j.1 → P (b (Fin.rev j)) (bd (Fin.rev i)) := h7
    refine ⟨h1, h2, h3, fun a i => ⟨hF' i _ (he a), ?_⟩, fun a i => ⟨?_, hV' i _ (he a)⟩, h5,
      fun i => ⟨hF' i _ hzS, ?_⟩, fun i => ⟨?_, hV' i _ hzS⟩, fun i j h => ⟨hF' j _ (hb i).1, ?_⟩,
      fun i j => hV' j _ (hb i).1⟩
    · simpa only [Fin.rev_rev] using (h4' a (Fin.rev i)).2
    · simpa only [Fin.rev_rev] using (h4' a (Fin.rev i)).1
    · simpa only [Fin.rev_rev] using (h6' (Fin.rev i)).2
    · simpa only [Fin.rev_rev] using (h6' (Fin.rev i)).1
    · simpa only [Fin.rev_rev] using h7' (Fin.rev j) (Fin.rev i) (by simp only [Fin.val_rev]; omega)
  · have hF' : ∀ i, ∀ s ∈ S, P (b i) s := hF
    have hV' : ∀ i, ∀ t ∈ S, P t (bd i) := hV
    have h4' : ∀ a i, P (bd i) (e a) ∧ P (e a) (b i) := h4
    have h6' : ∀ i, P (bd i) z ∧ P z (b i) := h6
    have h7' : ∀ i j : Fin k, i.1 ≤ j.1 → P (bd j) (b i) := h7
    exact ⟨h1, h2, h3, fun a i => ⟨(h4' a i).1, hV' i _ (he a)⟩, fun a i => ⟨hF' i _ (he a), (h4' a i).2⟩, h5,
      fun i => ⟨(h6' i).1, hV' i _ hzS⟩, fun i => ⟨hF' i _ hzS, (h6' i).2⟩,
      fun i j h => ⟨h7' i j h, hF' i _ (hb j).2⟩, fun i j => hF' i _ (hb j).1⟩
