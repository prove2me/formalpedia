-- Prove2me | solution 1 for GlobalTheory.LKDef.Regroup.summand_toCls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:24:46.019556+00:00
-- url     : https://prove2.me/submissions/08d19496-65c9-44f5-9ea9-cfb012dba5d7

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_10.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_03.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrbitFibreSwap
import Definitions.hex_76.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DformRelEquivalence
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_fa.hex_1a.Thm_GlobalTheory_LKDef_DPair_rel_pol_c_term


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LKDef GlobalTheory.LKDef.Regroup
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p}
variable (G)
variable {G}
variable (wt : Polynomial G.F → ℂ) (Kf : Subgroup G.GAf) (f : G.GAf → ℂ) (K' : Subgroup (Gr G 1))
  (f' : Gr G 1 → ℂ)
namespace GlobalTheory.LKDef.Regroup
theorem _root_.solution
    (hterm : ∀ (P : DPair G) (hm : (P.γ, P.c) ∈ GlobalTheory.LKCx.grp G P.β),
      P.term Kf f 1 K' f' =
        centSum (GlobalTheory.LKCx.toAfF G P.β P.trivAf.choose P.trivAf.choose_spec.choose P.trivAf.choose_spec.choose_spec)
          (GlobalTheory.LKCx.toP1 G P.β) (MonoidHom.id (Gr G 1)) Kf K' 1 f f' ⟨(P.γ, P.c), hm⟩)
    (hf : ∀ k ∈ Kf, ∀ g, f (k⁻¹ * g * k) = f g) (hf' : ∀ k ∈ K', ∀ g, f' (k⁻¹ * g * sigG G 1 k) = f' g)
    (x : Idx G) (h : RegAt G x) :
    wt (minpoly G.F (((Quotient.out x.2 : GlobalTheory.LKCx.grp G (Quot.out x.1).β).1.1 : G.Cˣ) : G.C)) *
      centSum (GlobalTheory.LKCx.toAfF G (Quot.out x.1).β (Quot.out x.1).trivAf.choose
          (Quot.out x.1).trivAf.choose_spec.choose (Quot.out x.1).trivAf.choose_spec.choose_spec)
        (GlobalTheory.LKCx.toP1 G (Quot.out x.1).β) (MonoidHom.id (Gr G 1)) Kf K' 1 f f' (Quotient.out x.2) =
      summand wt Kf f K' f' (toCls G ⟨x, h⟩) := by
  set M := mkPair (Quot.out x.1) (Quotient.out x.2) ⟨h.1, h.2.1⟩ with hM
  obtain ⟨hpol, -, ht⟩ := DPair.rel_pol_c_term p G _ _ (DPair.rel_out M)
  have hirr : Irreducible (Quot.out (Quot.mk DPair.Rel M : DCls G)).pol := by
    rw [← hpol]; exact h.2.2
  show _ = summand wt Kf f K' f' (Quot.mk _ M)
  unfold summand
  rw [if_pos hirr, ← hpol, ← ht Kf f 1 K' f' one_pos hf hf', hterm M (Quotient.out x.2).2]
  rfl
end GlobalTheory.LKDef.Regroup
