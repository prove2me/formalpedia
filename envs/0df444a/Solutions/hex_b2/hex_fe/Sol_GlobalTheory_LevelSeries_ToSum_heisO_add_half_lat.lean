-- Prove2me | solution 1 for GlobalTheory.LevelSeries.ToSum.heisO_add_half_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:47:03.641517+00:00
-- url     : https://prove2.me/submissions/71f452ac-9e14-4d6e-aec2-3f73785c6c15

import Mathlib
import Definitions.hex_2a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValRingLocRing
import Definitions.hex_c5.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TranslateSumVacuumMovedByAdelicPair
import Definitions.hex_df.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeisenbergOperatorFixThetaDatumAwaySplitPlaces
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulMemLatO
import Definitions.hex_06.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DatumFnLevPeriod
import Definitions.hex_eb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MovedLevPoint
import Definitions.hex_01.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLevelPointsTranslateMeanOfIntegralCombinat
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_c1.hex_b3.Thm_GlobalTheory_AdTh_MovedDatum_idem_div_mem
import Theorems.hex_b6.hex_73.Thm_GlobalTheory_AdTh_MovedDatum_natCast_mem_Mb
import Theorems.hex_5b.hex_50.Thm_GlobalTheory_AdTh_MovedDatum_two_mul_half
import Theorems.hex_6e.hex_21.Thm_GlobalTheory_Hk3_symplO_half_off
import Theorems.hex_1b.hex_80.Thm_GlobalTheory_LatticeStable_smul_mem_latO
import Theorems.hex_18.hex_e1.Thm_GlobalTheory_PlaceDatum_idemSum_mul_self
import Theorems.hex_95.hex_41.Thm_GlobalTheory_PlaceModel_heisL_heisL
import Theorems.hex_89.hex_9e.Thm_GlobalTheory_PlaceModel_isHalf_iff
import Theorems.hex_01.hex_89.Thm_GlobalTheory_PlaceVec_idemSum_mul_self
import Theorems.hex_1f.hex_7d.Thm_GlobalTheory_SelfDualGenus_one_notMem
import Theorems.hex_a6.hex_d2.Thm_GlobalTheory_SplitScalar_isHalf_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.SingleDatum GlobalTheory.CoverRead
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory.LevelSeries
noncomputable section
open GlobalTheory GlobalTheory.LevelSeries GlobalTheory.LevelSeries.ToSum
namespace GlobalTheory.LevelSeries.ToSum
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (V W : HSp D) (χV χW : (AE D)ˣ →* Circle) (om : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)) (ΛV : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (ΛW : Submodule (𝓞 D.host.E) (Fin W.rank → D.host.E)) (sW : D.what₂.Tau → Matrix (Fin W.rank) (Fin W.rank) ℂ) (f₀ : WO V W → ℂ), VacPair ψ θ V W χV χW om ΛV ΛW sW f₀ → ∀ (H : Geo.Tor.Host D.host.E) (l₂ : Geo.Tor.Level H) (e : AE D), IsHalfIdem l₂ e → ∀ x c : WO V W, IsHalf e x → c ∈ latO V W (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) (fun _ => True) → IsHalf e c → heisO ψ V W (x + c) f₀ = heisO ψ V W x f₀ := by
  intro D ψ θ V W χV χW om ΛV ΛW sW f₀ hP H l₂ e he x c hx hc hch
  obtain ⟨hp, -, -, -, -, -, -, -, hψ, hvac⟩ := hP
  obtain ⟨P, hIS, hPiff⟩ := he
  have hee := GlobalTheory.PlaceDatum.idemSum_mul_self hIS
  have hec : e * cA D e = 0 := hIS.2
  have hMb : ∀ PP ∈ P, ((l₂.M : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal := fun PP hPP =>
    (hPiff PP).1 hPP (GlobalTheory.AdTh.MovedDatum.natCast_mem_Mb l₂)
  have h2 : ∀ PP ∈ P, (2 : 𝓞 D.host.E) ∉ PP.asIdeal := by
    intro PP hPP h2
    refine PP.isPrime.one_notMem ?_
    obtain ⟨m, hm⟩ := l₂.odd
    have h1 : ((l₂.M : ℕ) : 𝓞 D.host.E) - 2 * (m : 𝓞 D.host.E) = 1 := by rw [hm]; push_cast; ring
    rw [← h1]
    exact sub_mem (hMb PP hPP) (Ideal.mul_mem_right _ _ h2)
  have ht := GlobalTheory.AdTh.MovedDatum.idem_div_mem hIS 2 h2
  have h2e : ((2 : 𝓞 D.host.E) : D.host.E) = 2 := map_ofNat (algebraMap (𝓞 D.host.E) D.host.E) 2
  rw [h2e] at ht
  have hc2 : (e * incA D (2⁻¹ : D.host.E)) • c ∈ latO V W (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) (fun _ => True) :=
    GlobalTheory.LatticeStable.smul_mem_latO D V W _ _ _ _ ht c hc
  have hcc : 2 • ((e * incA D (2⁻¹ : D.host.E)) • c) = c := by
    rw [← Nat.cast_smul_eq_nsmul (AE D), smul_smul, Nat.cast_ofNat, mul_left_comm,
      GlobalTheory.AdTh.MovedDatum.two_mul_half, mul_one]
    exact (GlobalTheory.SplitScalar.isHalf_iff e c).1 hch
  have hfix : heisO ψ V W c f₀ = f₀ := by
    rw [← hcc]
    exact hvac.lat.1 _ hc2
  have hoff : ∀ i j, cA D e * c i j = 0 := fun i j => by
    rw [← hch i j, ← mul_assoc, mul_comm (cA D e) e, hec, zero_mul]
  have hs : symplOH V W x c = 0 := by
    rw [symplOH, GlobalTheory.Hk3.symplO_half_off V W hx hoff, mul_zero]
  have hl := GlobalTheory.PlaceModel.heisL_heisL V W ψ x c f₀
  rw [hs, AddChar.map_zero_eq_one, one_smul] at hl
  change heisO ψ V W x (heisO ψ V W c f₀) = heisO ψ V W (x + c) f₀ at hl
  rw [← hl, hfix]
end GlobalTheory.LevelSeries.ToSum
