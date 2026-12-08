-- Prove2me | solution 1 for GlobalTheory.FlatTransLaw.flatBF_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T02:33:39.894711+00:00
-- url     : https://prove2.me/submissions/ee543b9f-7b43-4208-9997-00fd6eefe8e5

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_be.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalFlatMapFreeEntryTranslationLawsBesselToJaco
import Theorems.hex_9a.hex_d9.Thm_GlobalTheory_FlatTransLaw_symplO_skew
import Theorems.hex_7b.hex_f1.Thm_GlobalTheory_FlatTransLaw_mxAt_sand
import Theorems.hex_02.hex_93.Thm_GlobalTheory_FlatTransLaw_up_eq_extY
import Theorems.hex_bc.hex_13.Thm_GlobalTheory_FlatTransLaw_uInv_up
import Theorems.hex_a1.hex_1b.Thm_GlobalTheory_FlatTransLaw_value_dual
import Theorems.hex_37.hex_fd.Thm_GlobalTheory_FlatTransLaw_up_eq_incX
import Theorems.hex_84.hex_4b.Thm_GlobalTheory_FlatTransLaw_trace_iso
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_0e.Thm_GlobalTheory_AdelicU_IsSplitBasis_dual
import Theorems.hex_68.hex_02.Thm_GlobalTheory_MixModel_HypDec_symplO_incX_incAdj
import Theorems.hex_e6.hex_1a.Thm_GlobalTheory_OrientedHeis_symplO_skew
import Theorems.hex_60.hex_d2.Thm_GlobalTheory_PlaceModel_symplO_skew
import Theorems.hex_6e.hex_ec.Thm_GlobalTheory_SplitScalar_symplO_skew
import Theorems.hex_a3.hex_3e.Thm_GlobalTheory_WeilVacMove_symplO_skew
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FlatTransLaw
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.FlatTransLaw
theorem _root_.solution : ∀ (D : D7), FlatLaw D → GlobalTheory.FinPl.FlatLaws D → OmLoc D → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (p : Place D k) (ν : Measure k), ν.IsAddHaarMeasure → ∀ (ψ : AddChar (AF D.host.F) ℂ) (ψk : AddChar k Circle), p.IsChar ψ ψk → ∀ (ρ : ℕ) (B : BesLev D ρ) (J : JacLev D ρ) (st : StepBF ψ B J) (s : k), s ≠ 0 → ∀ (n n' : Type) [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] (c : ℕ) (FA : Frame k B.A.rank n') (F₀ : Frame k B.V₀.rank (n' ⊕ Unit)) (FV : Frame k B.V.rank (n' ⊕ Fin (c + 1))) (G₀ : Frame k J.W₀.rank n) (FW : Frame k J.W.rank (n ⊕ Fin c)), p.IsCoreFrame B s FA F₀ → p.IsBesFrame B s FA FV → p.IsJacFrame J s (p.hz B) G₀ FW → ∀ (Tm : SB (Matrix (n ⊕ Fin c) (n' ⊕ Fin (c + 1)) k) →ₗ[ℂ] (WO B.V J.W → ℂ)), p.IsModel ψ FV FW Tm → ∀ (r : n ⊕ Fin c) (q : n' ⊕ Fin (c + 1)), GlobalTheory.RootEx.Free (ρ + 1) (r, q) → (∀ i, q = Sum.inr i → ρ ≤ i.val) → ∀ (a : k) (Φ Φ' : SB (Matrix (n ⊕ Fin c) (n' ⊕ Fin (c + 1)) k)), (∀ t, Φ'.1 t = Φ.1 (t + Matrix.single r q a)) → flatBF st (Tm Φ') = (ψk (GlobalTheory.RootEx.ch (Matrix.single r q a)) : ℂ) • flatBF st (Tm Φ) := by
  intro D _ hLaws _ k _ _ _ _ _ _ p ν _ ψ ψk hψ ρ B J st s _ n n' _ _ _ _ c FA F₀ FV G₀ FW hC hB hJ Tm hTm r q hfree hq
    a Φ Φ' hΦ
  have hF := ((hLaws ψ (fun _ => True)).1 ρ B J st).Heisenberg₂
  rw [hTm.trans _ Φ Φ' hΦ]
  by_cases hqa : ∃ j : Fin (c + 1), q = Sum.inr j ∧ ρ < j.val
  · obtain ⟨j, rfl, hj⟩ := hqa
    have hm := mxAt_sand p (FV := FV) (FW := FW) r (Sum.inr j) a (1 : Mx D J.W.rank J.W.rank) B.d.jY
    rw [Matrix.one_mul] at hm
    rw [up_eq_extY p hC hB r j hj a, hF.dual _ (hTm.theta Φ) _ hm
      (uInv_up p hB hJ r j (fun l hl => by subst hl; exact hfree) a), value_dual p hψ hB hJ r j hj]
  · have hq' : ∀ j, q = Sum.inr j → j.val = ρ := fun j hj =>
      le_antisymm (not_lt.1 fun h => hqa ⟨j, hj, h⟩) (hq j hj)
    obtain ⟨l, rfl, hl⟩ : ∃ l : Fin c, r = Sum.inr l ∧ l.val < ρ := by
      rcases r with m | l <;> rcases q with m' | j
      · exact hfree.elim
      · have h1 : ρ + 1 < j.val + 1 := hfree
        have := hq' j rfl
        omega
      · exact ⟨l, rfl, Nat.lt_of_succ_lt_succ hfree⟩
      · exact ⟨l, rfl, hq' j rfl ▸ hfree⟩
    rw [up_eq_incX p hB hJ l hl q hq' a, hF.iso _ (hTm.theta Φ) _ (mxAt_sand p _ _ _ _ _), symplO_skew,
      HypDec.symplO_incX_incAdj, trace_iso p hB hJ l hl q hq', LinearMap.map_neg, neg_neg, hψ]
    rfl
end GlobalTheory.FlatTransLaw
