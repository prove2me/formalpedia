-- Prove2me | solution 1 for GlobalTheory.DegCnt.MidLayer.exists_eichler
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:37:34.182134+00:00
-- url     : https://prove2.me/submissions/401b6a22-093a-496a-bdb8-253e1d7daa20

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_b9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvVolEqInfMulSupAndMono
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_5e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormTerminalDeterminantStatement
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairDefiniteThetaLatticeLeFixedIndexBoundStatement
import Definitions.hex_62.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnramStatement
import Definitions.hex_aa.hex_6b.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExistsHasLeadingCoeffOfMemSpanBelow
import Definitions.hex_3c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarInvVolumeMiddleLayerEichlerLe
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_54.hex_e1.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_inN
import Theorems.hex_66.hex_fe.Thm_Formalism_HermitianLatticeCounting_P_X_iso
import Theorems.hex_13.hex_1f.Thm_Formalism_HermitianLatticeCounting_P_eich_apply
import Theorems.hex_0d.hex_da.Thm_Formalism_HermitianLatticeCounting_P_eich_good
import Theorems.hex_e8.hex_58.Thm_Formalism_HermitianLatticeCounting_P_eichlerMapIsometry
import Theorems.hex_46.hex_8f.Thm_Formalism_HermitianLatticeCounting_P_isotropicSpan_le_jointSpan_left
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_11.hex_36.Thm_GlobalTheory_DegCnt_InnerLat_X_iso
import Theorems.hex_d6.hex_a1.Thm_GlobalTheory_HermLat_mem_perp_iff
import Theorems.hex_4c.hex_94.Thm_GlobalTheory_UnipStab_mem_R
import Theorems.hex_d3.hex_9b.Thm_GlobalTheory_UnipStab_mem_fixing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical nonZeroDivisors
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.MidLayer
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  {H : HermSpace K V} {r : ℕ} (N : NF H r)
namespace GlobalTheory.DegCnt.MidLayer
theorem _root_.solution {w₀ : 𝓞 K} (hw₀ : (w₀ : K) + star (w₀ : K) = 1) {Λ : Submodule (𝓞 K) V}
    (hΛ : ∀ x ∈ Λ, ∀ y ∈ Λ, H.B x y ∈ (1 : Submodule (𝓞 K) K)) {x v : V} (hx : x ∈ Λ)
    (hxI : x ∈ II N.F N.F') (hv : v ∈ Λ) (hvW : v ∈ N.Wt) :
    ∃ s ∈ N.Gam Λ ⊓ N.R1, ∀ a, row N a s = H.B (N.ist a) x • (II N.F N.F').mkQ v := by
  obtain ⟨u, hu_eq⟩ : ∃ u : V, u = -v := ⟨_, rfl⟩
  have hu : u ∈ Λ := by rw [hu_eq]; exact Λ.neg_mem hv
  have hII : x ∈ N.F.X ⊓ N.F'.X := hxI
  have hX : x ∈ N.F.X := (Submodule.mem_inf.1 hII).1
  have hxx : H.B x x = 0 := Formalism.HermitianLatticeCounting.P.X_iso N.F hX hX
  have hV0x : x ∈ V0 N.F N.F' := Formalism.HermitianLatticeCounting.P.isotropicSpan_le_jointSpan_left N.F N.F' hX
  have hvW' : v ∈ GlobalTheory.HermLat.perp H (V0 N.F N.F' ⊔ N.Ist) := hvW
  have hvy : ∀ y ∈ V0 N.F N.F', H.B v y = 0 := fun y hy =>
    (GlobalTheory.HermLat.mem_perp_iff H _ v).1 hvW' y (Submodule.mem_sup_left hy)
  have hyv : ∀ y ∈ V0 N.F N.F', H.B y v = 0 := fun y hy => by
    rw [← H.herm v y, hvy y hy, star_zero]
  have hyu : ∀ y ∈ V0 N.F N.F', H.B y u = 0 := fun y hy => by
    rw [hu_eq, map_neg, hyv y hy, neg_zero]
  have hxu : H.B x u = 0 := hyu x hV0x
  have hsa : star (H.B u u) = H.B u u := H.herm u u
  obtain ⟨b, hb⟩ := Submodule.mem_one.1 (hΛ u hu u hu)
  obtain ⟨c, hc_eq⟩ : ∃ c : K, c = -((w₀ : K) * H.B u u) := ⟨_, rfl⟩
  have hc : c + star c = -H.B u u := by
    rw [hc_eq]
    simp only [star_neg, star_mul', hsa]
    linear_combination (-H.B u u) * hw₀
  have hcint : c ∈ (1 : Submodule (𝓞 K) K) := by
    rw [hc_eq]
    exact Submodule.mem_one.2 ⟨-(w₀ * b), by rw [map_neg, map_mul, hb]⟩
  have hscint : star c ∈ (1 : Submodule (𝓞 K) K) := by
    have e : star c = -c - H.B u u := by linear_combination hc
    rw [e]
    exact Submodule.sub_mem _ (Submodule.neg_mem _ hcint) (hΛ u hu u hu)
  have hsm : ∀ t ∈ (1 : Submodule (𝓞 K) K), ∀ z ∈ Λ, t • z ∈ Λ := by
    intro t ht z hz
    obtain ⟨a, rfl⟩ := Submodule.mem_one.1 ht
    rw [algebraMap_smul]
    exact Λ.smul_mem a hz
  have hint : ∀ (U : V) (C : K), U ∈ Λ → C ∈ (1 : Submodule (𝓞 K) K) → ∀ z ∈ Λ,
      Formalism.HermitianLatticeCounting.S6.eich H x U C z ∈ Λ := by
    intro U C hU hC z hz
    rw [Formalism.HermitianLatticeCounting.P.eich_apply]
    exact Λ.add_mem (Λ.add_mem hz (Λ.sub_mem (hsm _ (hΛ z hz U hU) x hx) (hsm _ (hΛ z hz x hx) U hU)))
      (hsm C hC _ (hsm _ (hΛ z hz x hx) x hx))
  obtain ⟨-, hleft, hright⟩ := Formalism.HermitianLatticeCounting.P.eichlerMapIsometry K V H x u c hxx hxu hc
  let s : V ≃ₗ[K] V := LinearEquiv.ofLinear (Formalism.HermitianLatticeCounting.S6.eich H x u c)
    (Formalism.HermitianLatticeCounting.S6.eich H x (-u) (star c)) (LinearMap.ext fun y => hright y) (LinearMap.ext fun y => hleft y)
  have hgood := Formalism.HermitianLatticeCounting.P.eich_good Formalism.HermitianLatticeCounting.P.eichlerMapIsometry N.F N.F' hxI hyu hc
  have hinN := Formalism.HermitianLatticeCounting.P.GoodMap.inN N.F N.F' hgood
  have hsR : s ∈ N.R := (GlobalTheory.UnipStab.mem_R N s).2 ⟨hinN.1, hinN.2⟩
  have hsfix : s ∈ N.fixing (V0 N.F N.F') := (GlobalTheory.UnipStab.mem_fixing N _ s).2 fun y hy => hgood.2.2.1 y hy
  have hstab : s • Λ = Λ := by
    apply le_antisymm
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hy
      exact hint u c hu hcint z hz
    · intro y hy
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).2
        ⟨Formalism.HermitianLatticeCounting.S6.eich H x (-u) (star c) y, hint (-u) (star c) (Λ.neg_mem hu) hscint y hy, hright y⟩
  have hGam : s ∈ N.Gam Λ := by
    show s ∈ N.R ⊓ MulAction.stabilizer (V ≃ₗ[K] V) Λ
    exact Subgroup.mem_inf.2 ⟨hsR, MulAction.mem_stabilizer_iff.2 hstab⟩
  have hR1 : s ∈ N.R1 := by
    show s ∈ N.R ⊓ N.fixing (V0 N.F N.F')
    exact Subgroup.mem_inf.2 ⟨hsR, hsfix⟩
  refine ⟨s, Subgroup.mem_inf.2 ⟨hGam, hR1⟩, fun a => ?_⟩
  have h0' : (Submodule.Quotient.mk x : V ⧸ II N.F N.F') = 0 := (Submodule.Quotient.mk_eq_zero _).2 hxI
  have e : s (N.ist a) - N.ist a =
      (H.B (N.ist a) u • x - H.B (N.ist a) x • u) + c • H.B (N.ist a) x • x := by
    show Formalism.HermitianLatticeCounting.S6.eich H x u c (N.ist a) - N.ist a = _
    rw [Formalism.HermitianLatticeCounting.P.eich_apply]
    abel
  show (II N.F N.F').mkQ (s (N.ist a) - N.ist a) = _
  rw [e, hu_eq]
  simp [h0']
end GlobalTheory.DegCnt.MidLayer
