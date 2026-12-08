-- Prove2me | solution 2 for GlobalTheory.LevelActAnyField.actLaws_of_action_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:01:09.300483+00:00
-- url     : https://prove2.me/submissions/1167962f-002d-43fa-a616-1ea806d0a91d

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_36.hex_91.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LevelMoveModuliUniqueUniversalTriple
import Definitions.hex_13.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueFramedPointMoveUniversalTriple
import Definitions.hex_c3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointMoveCalculus
import Definitions.hex_68.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrMoveTransfer
import Definitions.hex_e1.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeRationalTranslateInvariance
import Definitions.hex_d5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceLatticeFractionalMultipleAgree
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_dc.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelCoefficientCompatibility
import Theorems.hex_12.hex_0c.Thm_GlobalTheory_LevelActAnyField_exists_move_of_sim
import Theorems.hex_bf.hex_d4.Thm_P2M_GlobalTheory_LevelActAnyField_frMove_transfer__b2183f095f0a
import Theorems.hex_e8.hex_52.Thm_GlobalTheory_Frames_frMap_unique_refl_iff
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_d7.hex_27.Thm_GlobalTheory_LevelActionLaws_eta_congr
import Theorems.hex_24.hex_39.Thm_GlobalTheory_Moduli_LevelAction_eta_congr
import Theorems.hex_77.hex_2e.Thm_GlobalTheory_MoveCalc_frMove_calculus
import Theorems.hex_d0.hex_b5.Thm_GlobalTheory_exists_sim_of_aut_mod
import Theorems.hex_33.hex_6a.Thm_GlobalTheory_exists_unique_frMove
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelActAnyField
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.LevelActionLaws
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {D : Datum H}
  {l : Level H}
namespace GlobalTheory.LevelActAnyField
theorem _root_.solution (hpq : 1 ≤ D.p + D.q) (hA : l.A.Coprime l.M) (Xo : Moduli D l) (c : Coeff l)
    {G : Type} [Group G] (lev : G → D.La →ₗ[𝓞 E] D.La)
    (h1 : ∀ a, lev 1 a - a ∈ l.Mb • (⊤ : Submodule (𝓞 E) D.La))
    (hm : ∀ g g' a, lev (g * g') a - lev g (lev g' a) ∈ l.Mb • (⊤ : Submodule (𝓞 E) D.La)) :
    ActLaws (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z) (fun t y y' => FrBor t y y')
      (fun {S : Type} [CommRing S] [Algebra c.F S] (g' : G) (y y' : FrPt Xo c S) =>
        levActR (Xo := Xo) (c := c) (fun g => (lev g, LinearMap.id)) g' y y') := by
  have hs : ∀ g : G, ∃ s : Sim D, (∀ a, s.f l.M a - lev g a ∈ l.Mb • (⊤ : Submodule (𝓞 E) D.La)) ∧
      (∀ a, D.ModN l.A (s.f l.A a - a)) ∧ (l.A : ℤ) ∣ s.ν l.A - 1 := fun g => by
    refine GlobalTheory.exists_sim_of_aut_mod E H D l l.A (lev g) hpq l.A_pos hA fun x hx => ?_
    have a1 : lev g⁻¹ (lev g x) ∈ l.Mb • (⊤ : Submodule (𝓞 E) D.La) := by
      have := Submodule.mem_map_of_mem (f := lev g⁻¹) hx
      rw [Submodule.map_smul''] at this
      exact Submodule.smul_mono le_rfl le_top this
    have a2 := hm g⁻¹ g x
    rw [inv_mul_cancel] at a2
    have e : x = (lev 1 x - lev g⁻¹ (lev g x)) + lev g⁻¹ (lev g x) - (lev 1 x - x) := by abel
    rw [e]
    exact sub_mem (add_mem a2 a1) (h1 x)
  obtain ⟨⟨ι, hι, hone⟩, hmul, hnb⟩ := GlobalTheory.MoveCalc.frMove_calculus E H D l Xo c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g S _ _ y
    obtain ⟨ρ, ν, i, h⟩ := exists_move_of_sim hpq Xo _ (hs g)
    obtain ⟨y', hy'⟩ := (GlobalTheory.exists_unique_frMove E H D l Xo c ρ ν h.1 S y).1
    exact ⟨y', ρ, ν, i, h, hy'⟩
  · intro g S _ _ y y' y'' h' h''
    obtain ⟨ρ, ν, i, h, hm⟩ := h'
    have hm' := frMove_transfer' hpq Xo c _ (hs g) i h h''
    obtain rfl := (GlobalTheory.exists_unique_frMove E H D l Xo c ρ ν h.1 S y).2 y' y'' ν rfl hm hm'
    exact (GlobalTheory.Frames.frMap_unique_refl_iff E H D l Xo c S S (AlgHom.id c.F S) y').2.1
  · intro S _ _ y
    refine ⟨𝟙 _, ι, inferInstance, ⟨Category.id_comp _, fun a => ?_, fun a => ?_⟩, hone S y⟩
    · rw [hι, Category.comp_id, Category.id_comp]
      exact congrArg _ (eta_congr Xo (h1 a))
    · rw [hι, Category.comp_id, Category.id_comp]
      rfl
  · intro g g' S _ _ y y' y'' h h'
    obtain ⟨ρ, ν, i, h, hv⟩ := h
    obtain ⟨ρ', ν', i', h', hv'⟩ := h'
    obtain ⟨μ, hμ, hc⟩ := hmul ρ ρ' ν ν'
    refine ⟨ρ ≫ ρ', μ, inferInstance, ⟨?_, fun a => ?_, fun a => ?_⟩, hc S y y' y'' hv hv'⟩
    · rw [Category.assoc, h'.1, h.1]
    · have e : Xo.univ.eta (lev (g * g') a) = Xo.univ.eta (lev g (lev g' a)) := eta_congr Xo (hm g g' a)
      have b1 : (Xo.univ.eta (lev g (lev g' a))).left ≫ ν.φ = ρ ≫ (Xo.univ.eta (lev g' a)).left := h.2.1 _
      have b2 : (Xo.univ.eta (lev g' a)).left ≫ ν'.φ = ρ' ≫ (Xo.univ.eta a).left := h'.2.1 _
      show (Xo.univ.eta (lev (g * g') a)).left ≫ μ.φ = _
      rw [e, hμ, ← Category.assoc, b1, Category.assoc, b2, Category.assoc]
    · have b1 : (Xo.univ.etaA a).left ≫ ν.φ = ρ ≫ (Xo.univ.etaA a).left := h.2.2 _
      have b2 : (Xo.univ.etaA a).left ≫ ν'.φ = ρ' ≫ (Xo.univ.etaA a).left := h'.2.2 _
      show (Xo.univ.etaA a).left ≫ μ.φ = _
      rw [hμ, ← Category.assoc, b1, Category.assoc, b2, Category.assoc]
  · intro g S T _ _ _ _ φ y y' z z' hyz hy hz
    obtain ⟨ρ, ν, i, h, hm⟩ := hy
    exact (hnb ρ ν).1 S T φ y y' z z' hyz hm (frMove_transfer' hpq Xo c _ (hs g) i h hz)
  · intro g S _ _ t y y' z z' hyz hy hz
    obtain ⟨ρ, ν, i, h, hm⟩ := hy
    exact (hnb ρ ν).2 S t y y' z z' hyz hm (frMove_transfer' hpq Xo c _ (hs g) i h hz)
end GlobalTheory.LevelActAnyField
