-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ObjectsChow_SectionCycleModP_proof_65f20e0efadb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:45:13.419921+00:00
-- url     : https://prove2.me/submissions/31fd2340-e57b-41da-8a04-874ff26b03da

import Mathlib
import Definitions.hex_5c.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsSectionCycleModP
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_ba.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialMultAt
import Definitions.hex_23.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PSectionCycleModP
import Theorems.hex_58.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_SectionCycleModP_red_surjective_a48c3a6c41a5
import Theorems.hex_c1.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_SectionCycleModP_red_X_53178d8c0400
import Theorems.hex_3b.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_SectionCycleModP_finIdeal_map_f1c0c4b836c7
import Theorems.hex_6f.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_SectionCycleModP_ker_red_le_0eaf1c93d5e3
import Theorems.hex_ea.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_SectionCycleModP_comap_map_red_bd3b79ee48f3
import Theorems.hex_af.hex_41.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_SectionCycleModP_isRelevant_map_iff_496fad053dfd
import Theorems.hex_6c.hex_28.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_SectionCycleModP_localMult_map_c6b563552cbf
import Theorems.hex_1f.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_VerticalPartMultiplicity_isRelevant_map_iff_73b1e612cfb4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open GroundTheory.Heights₂.Heights.ObjectsChow
open GroundTheory.Heights₂.Heights.ObjectsChow.SectionCycleModP
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsMultiProjPrime)
variable {n : ℕ} {F : Type} [Field F]
namespace GroundTheory.Heights₂.Heights.ObjectsChow.SectionCycleModP
theorem _root_.solution : SectionCycleModP.Statement := by
  intro n p W F _ hp _ hpW hF hpF i _
  classical
  have hsurj := red_surjective (n := n) hF
  set s : MRing (PBlk n) := X ⟨(), i⟩ with hs
  set J := W ⊔ Ideal.span {s} with hJdef
  have hkJ : RingHom.ker (red n F) ≤ J := (ker_red_le hp hpF hpW).trans le_sup_left
  have hlin : linForm (Pi.single i (1 : F)) = X i := by
    simp [linForm, Pi.single_apply]
  have hJF : (IndefiniteRowSideFullHecke.ArithBezout.finIdeal W).map (MvPolynomial.map (Int.castRingHom F)) ⊔
      Ideal.span {linForm (Pi.single i (1 : F))} = J.map (red n F) := by
    rw [finIdeal_map, hlin, hJdef, Ideal.map_sup, Ideal.map_span, Set.image_singleton, hs, red_X]
  have hmin : (J.map (red n F)).minimalPrimes = Ideal.map (red n F) '' J.minimalPrimes := by
    rw [Ideal.minimalPrimes_map_of_surjective hsurj, sup_eq_left.mpr hkJ]
  have hfun : (fun W' => (IndefiniteRowSideFullHecke.ArithBezout.finIdeal W').map (MvPolynomial.map (Int.castRingHom F))) =
      Ideal.map (red n F) := funext finIdeal_map
  have hsupp : ∀ W', W' ∈ (ReciprocityTheory.ChartRestriction.G.Geo.divCycle W s).support →
      W' ∈ ReciprocityTheory.ChartRestriction.G.Geo.divSupp W s := by
    intro W' hW'
    rw [Finsupp.mem_support_iff] at hW'
    by_contra h
    apply hW'
    simp only [ReciprocityTheory.ChartRestriction.G.Geo.divCycle, Finsupp.ofSupportFinite_coe, if_neg h]
  have hS : ((ReciprocityTheory.ChartRestriction.G.Geo.divCycle W s).support : Set (Ideal (MRing (PBlk n)))) ⊆
      {W' | J ≤ W'} := fun W' h => (hsupp W' h).1.1.2
  have hinj : Set.InjOn (Ideal.map (red n F)) {W' : Ideal (MRing (PBlk n)) | J ≤ W'} :=
    fun a ha b hb hab => by
      rw [← comap_map_red hF (hkJ.trans ha), ← comap_map_red hF (hkJ.trans hb), hab]
  unfold divCycle
  rw [hJF, hfun]
  ext Q
  by_cases hQ : ∃ W' ∈ ReciprocityTheory.ChartRestriction.G.Geo.divSupp W s, W'.map (red n F) = Q
  · obtain ⟨W', hW', rfl⟩ := hQ
    rw [Finsupp.mapDomain_apply' _ _ hS hinj hW'.1.1.2]
    have hrel : W'.map (red n F) ∈ relComps (J.map (red n F)) :=
      ⟨hmin ▸ ⟨W', hW'.1, rfl⟩, (isRelevant_map_iff hF (hkJ.trans hW'.1.1.2)).mpr hW'.2⟩
    have := hW'.1.1.1
    simp only [fundCycle, Finsupp.onFinset_apply, if_pos hrel, ReciprocityTheory.ChartRestriction.G.Geo.divCycle,
      Finsupp.ofSupportFinite_coe, if_pos hW']
    exact localMult_map hF hkJ hW'.1.1.2
  · have hR : Finsupp.mapDomain (Ideal.map (red n F)) (ReciprocityTheory.ChartRestriction.G.Geo.divCycle W s) Q = 0 := by
      rw [← Finsupp.notMem_support_iff]
      intro h
      obtain ⟨W', hW', rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
      exact hQ ⟨W', hsupp W' hW', rfl⟩
    rw [hR, fundCycle, Finsupp.onFinset_apply, if_neg]
    rintro ⟨hQm, hQr⟩
    rw [hmin] at hQm
    obtain ⟨W', hW', rfl⟩ := hQm
    exact hQ ⟨W', ⟨hW', (isRelevant_map_iff hF (hkJ.trans hW'.1.2)).mp hQr⟩, rfl⟩
end GroundTheory.Heights₂.Heights.ObjectsChow.SectionCycleModP
