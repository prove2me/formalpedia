-- Prove2me | solution 2 for GlobalTheory.HeckeOffLevel.hecke_keeps_and_commutes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:51:06.10769+00:00
-- url     : https://prove2.me/submissions/e43e7b71-15f2-4c28-a368-6333c50b4033

import Mathlib
import Definitions.hex_d4.hex_d4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarSectionLift
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TwistedLevelValues
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_fe.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IdemOfIsPrimeIdem
import Definitions.hex_59.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeKeepsAndCommutes
import Theorems.hex_ca.hex_94.Thm_GlobalTheory_HeckeOffLevel_sep_of_offS
import Theorems.hex_ca.hex_f6.Thm_GlobalTheory_HeckeOffLevel_hasType_heckeLin
import Theorems.hex_41.hex_a7.Thm_GlobalTheory_HeckeOffLevel_actL_heckeLin
import Theorems.hex_d0.hex_b9.Thm_GlobalTheory_MultMem_mem_mult_iff
import Theorems.hex_4a.hex_1c.Thm_GlobalTheory_SphericalOps_isMultMap_heckeOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeckeOffLevel
variable {D : D7}
variable {V : HSp D} {β : GL (Fin V.rank) (Lev.EAf D)} {L : LevDat D.host.E ℂ V.rank}
variable {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} {N : ℕ}
  {S : Finset (HeightOneSpectrum (𝓞 D.host.F))} {Q : HeightOneSpectrum (𝓞 D.host.E)} {d : List ℤ} {Rp : Finset (GA D V)}
namespace GlobalTheory.HeckeOffLevel
theorem _root_.solution : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks), R.toLevCh.Is A.μ0 → R.models_inf → ∀ (i : Fin D.R.m) (Q : HeightOneSpectrum (𝓞 D.host.E)) (d : List ℤ) (Rp : Finset (GA D (Wc D i))), GlobalTheory.IndefiniteRowSideFullHecke.AdelicScalarSectionLift.IsHecke R i Q d Rp → (∀ σ, ∀ U ∈ R.Wall i σ, heckeOn (R.MW i σ) Rp U ∈ R.Wall i σ) ∧ ∀ (g0 : G0 R.Pg D.R.r) (Φ : GA D (Wc D i) → ℂ), Lev.HasType (Wc D i) (R.βW i) (R.datWp i R.triv) Φ → actL (Wc D i) (R.βW i) (R.datWp i R.triv) g0 (heckeLin (Wc D i) Rp Φ) = heckeLin (Wc D i) Rp (actL (Wc D i) (R.βW i) (R.datWp i R.triv) g0 Φ) := by
  intro D G _ _ Pl0 T0 A Ks _ _ _ R hL _ i Q d Rp h
  obtain ⟨c, hB⟩ := hL.βW i
  have hN : (((1 ^ c : ℕ) : ℕ) : 𝓞 D.host.E) ∉ Q.asIdeal := by
    rw [one_pow, Nat.cast_one]
    exact (Ideal.ne_top_iff_one _).1 Q.isPrime.ne_top
  have hS : OffS D (GlobalTheory.IndefiniteRowSideFullHecke.AdelicScalarSectionLift.finS R) Q := by
    obtain ⟨_, _, _, _, hS, -⟩ := h
    exact hS
  have hP : ∀ PP, PP ∈ (R.datWp i R.triv).Pg ∨ PP ∈ (R.datWp i R.triv).Q → PP ≠ Q ∧ ¬ Lev.IsConjPl PP Q := by
    classical
    rintro PP (hP | hP)
    · exact sep_of_offS hS (by
        unfold GlobalTheory.IndefiniteRowSideFullHecke.AdelicScalarSectionLift.finS
        exact Finset.mem_image.2 ⟨PP, hP, rfl⟩)
    · exact absurd hP (Finset.notMem_empty _)
  refine ⟨fun σ U hU => ?_, fun g0 Φ hΦ => actL_heckeLin hB hN hP h g0 hΦ⟩
  unfold RealDat.Wall at hU ⊢
  rw [GlobalTheory.MultMem.mem_mult_iff] at hU ⊢
  refine GlobalTheory.SphericalOps.isMultMap_heckeOn hU (fun k hk => ?_) fun v => hasType_heckeLin hB hN hP h (hU.lev v)
  obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, -, -, hc⟩ := h
  exact (hc.1 k hk).1
end GlobalTheory.HeckeOffLevel
