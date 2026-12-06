-- Prove2me | solution 1 for PositivityTheory.RL.vacLine
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:22:33.119571+00:00
-- url     : https://prove2.me/submissions/61d48eb9-e918-463b-94c2-54af7dd766a4

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_ed.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBoundPolyMulExp
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Theorems.hex_c8.hex_dc.Thm_PositivityTheory_RL_Fock_Heis_eq_zero_of_neg
import Theorems.hex_96.hex_9a.Thm_PositivityTheory_RL_Fock_Heis_vac_unique
import Theorems.hex_86.hex_e0.Thm_PositivityTheory_RL_Fock_exists_heis
import Theorems.hex_41.hex_09.Thm_PositivityTheory_RL_Fock_hop_one
import Theorems.hex_26.hex_60.Thm_PositivityTheory_RL_Fock_iota_injective
import Theorems.hex_28.hex_62.Thm_PositivityTheory_RL_Fock_iota_sumPl
import Theorems.hex_fb.hex_53.Thm_PositivityTheory_RL_Fock_iota_tprod
import Theorems.hex_59.hex_1c.Thm_PositivityTheory_RL_Fock_tw_J
import Theorems.hex_da.hex_76.Thm_PositivityTheory_RL_Fock_tw_untw
import Theorems.hex_e4.hex_a4.Thm_PositivityTheory_RL_actsLaws
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open scoped SchwartzMap LineDeriv
open MeasureTheory Complex
namespace PositivityTheory.RL.Fock
namespace Heis
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : Type} [Fintype L] (H : Heis V L)
end Heis
end PositivityTheory.RL.Fock
end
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
open scoped SchwartzMap LineDeriv
open MeasureTheory Complex
open PositivityTheory.RL
open scoped TensorProduct Matrix Classical
open Fock NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
theorem solution : GlobalTheory.RealLift.DerEx → GlobalTheory.RealLift.VacLine := by
  intro hD F E _ _ _ _ _ σ α β κ _ _ _ _ _ P Q R S ψ τ JA JB d a b A C Φ h hψ hfr hΦ f₀ ε hf
  obtain ⟨H, hU, hH⟩ := exists_heis hD d h hψ hfr
  have hI : ∀ c T, H.D (tw c) (Φ T) = Φ (sumPl (fun w => heisOp (c w)) T) := fun c T => by
    obtain ⟨u, hu, hc⟩ := hU c
    exact (actsLaws F κ _ _ _).2.2.2.2 _ (hH u hu c hc _) (hΦ.2 u hu c hc T)
  have h1 : iota (InfinitePlace F) (Ln P Q R S) (PiTensorProduct.tprod ℂ fun _ => 1) = 1 := by simp [iota_tprod]
  have hG : H.Vac (Φ (PiTensorProduct.tprod ℂ fun _ => 1)) := fun z => by
    rw [← tw_untw (I • z), hI, ← tw_untw z, hI, ← map_smul, tw_untw]
    congr 1
    apply iota_injective
    rw [map_smul, iota_sumPl, iota_sumPl, tw_untw, tw_untw, h1, hop_one]
  have hG0 : Φ (PiTensorProduct.tprod ℂ fun _ => 1) ≠ 0 := fun e => by
    rw [hΦ.1 (e.trans (map_zero Φ).symm), map_zero] at h1
    exact zero_ne_one h1
  have hε : ∀ z : InfinitePlace F × Ln P Q R S → ℂ,
      H.D (fun p => ((ε p.1 : ℤ) : ℂ) * I * z p) f₀ = I • H.D z f₀ := fun z => by
    obtain ⟨u, hu, hc⟩ := hU (untw z)
    obtain ⟨u', hu', hc'⟩ := hU fun w => (((ε w : ℤ) : ℂ) * I) • (Jm P Q * untw z w * Jm R S)
    have e := hf u u' hu hu' _ hc hc' _ _ (hH u hu _ hc f₀) (hH u' hu' _ hc' f₀)
    rw [funext (tw_J ε (untw z)), tw_untw] at e
    exact e
  by_cases hp : ∀ p : InfinitePlace F × Ln P Q R S, ε p.1 = 1
  · refine H.vac_unique (fun z => ?_) hG hG0
    rw [← hε]
    congr 2
    funext p
    simp [hp p]
  · push Not at hp
    obtain ⟨p, hp⟩ := hp
    have hm : ε p.1 = -1 := (Int.units_eq_one_or _).resolve_left hp
    refine ⟨0, (H.eq_zero_of_neg (c := Pi.single p 1) (by simp) ?_).trans (zero_smul _ _).symm⟩
    have e : (fun q => ((ε q.1 : ℤ) : ℂ) * I * (Pi.single p 1 : InfinitePlace F × Ln P Q R S → ℂ) q) =
        (-1 : ℝ) • I • (Pi.single p 1 : InfinitePlace F × Ln P Q R S → ℂ) := by
      funext q
      by_cases hq : q = p
      · subst hq; simp [hm]
      · simp [hq]
    have e2 := hε (Pi.single p 1)
    rw [e, H.D_smul] at e2
    rw [neg_smul, ← e2]
    simp
