-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.Fin.exists_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:15:56.153867+00:00
-- url     : https://prove2.me/submissions/cba646c0-cf4d-4023-ab73-84467042455d

import Definitions.hex_0e.hex_55.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_Plane
import Definitions.hex_5c.hex_9e.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_CoefficientSpans
import Theorems.hex_20.hex_ed.Thm_PositivityTheory_ThKG_Loc_Cone_Fin_locCo_smul
import Theorems.hex_e1.hex_1e.Thm_PositivityTheory_ThKG_Loc_Cone_Fin_lat_compact
import Theorems.hex_c0.hex_56.Thm_PositivityTheory_ThKG_Loc_Cone_Fin_exists_nat
import Theorems.hex_a6.hex_51.Thm_PositivityTheory_ThKG_Loc_Cone_Fin_psi_lc
import Theorems.hex_70.hex_e0.Thm_PositivityTheory_ThKG_Loc_Cone_Fin_schr_fix
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKG.Loc.Cone.Fin
open scoped TensorProduct NNReal Matrix nonZeroDivisors GlobalTheory.VacAny Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.LatVac
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d n₁ d₁ : ℕ}
  {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}
attribute [local instance] PositivityTheory.ThK.kc_ring PositivityTheory.ThK.adele_t2Space PositivityTheory.ThK.kc_smul
namespace PositivityTheory.ThKG.Loc.Cone.Fin
theorem _root_.solution {B : Base F E} (hB : B.IsGood σ) {r s r' s'} (hX : X.IsHerm σ B r s) (hW : W.IsSkew σ B r' s')
    (M : Model σ X W) (v : Pl F) {φ : Fl F v n d} (hφ : φ ∈ SB _) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ γ ∈ latAtV X W v, rv B M v ((N : AF F) • γ) φ = φ := by
  obtain ⟨C, hC, h⟩ := lat_compact hX hW M v
  have h1 : ∀ᶠ x in 𝓝 (0 : Fv F v), ∀ w ∈ C, schr (psiAt B.ψ v) (x • w) φ = φ := by
    refine hC.eventually_forall_of_forall_eventually fun w _ => ?_
    have t : Tendsto (fun z : Fv F v × _ => z.1 • z.2) (𝓝 (0, w)) (𝓝 0) := by
      have := (continuous_smul (M := Fv F v)).tendsto (0, w)
      rwa [zero_smul] at this
    exact t.eventually (schr_fix (psi_lc hB v) hφ)
  obtain ⟨N, hN, h2⟩ := exists_nat v h1
  exact ⟨N, hN, fun γ hγ => by rw [rv, locCo_smul, map_natCast]; exact h2 _ (h γ hγ)⟩
end PositivityTheory.ThKG.Loc.Cone.Fin
