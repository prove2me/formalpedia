-- Prove2me | solution 1 for LateralTheory.E.ULAPf.ULA_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T15:41:37.291575+00:00
-- url     : https://prove2.me/submissions/7b974ee1-40cf-4d7b-99d8-4e6204e5d34d

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_f2.hex_a6.Def_Development_EtaleCohomology_EtaleSheaves_SpSOfIntegralInjective
import Theorems.hex_a6.hex_5a.Thm_LateralTheory_E_ULAPf_spS_of_integral_injective
import Theorems.hex_5f.hex_d5.Thm_LateralTheory_E_ULAPf_SpS_comp
import Theorems.hex_26.hex_33.Thm_LateralTheory_E_t_E3Cut_RE_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ULAPf
open LateralTheory.E.t_E3Cut
namespace LateralTheory.E.ULAPf
theorem _root_.solution (hS : Stalk) (hP : AlgResProps) (hE : AICExt) (hD : DomCover) (hL : LocIE) (hU : ULAStalk) : ULA := by
  intro H q _ i A X h hq hA hX hIE hloc C c hc
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hP
  refine hS H q i (pC A ≫ h) hq (fun _ c => AlgRes c) ?_ ?_ ?_ C c hc
  · intro C D E Z c f g u v hpo _ hf hg
    have hv : AlgRes v := p3 f g u v hpo (p2 c f hf)
    have := p1 (c ≫ g) v hg hv
    rw [hpo.w, ← Category.assoc]; exact this
  · intro C D c f hc hf
    exact p1 c f hc (p4 f hf)
  · intro C c hc
    obtain ⟨D0, g0, hg0i, hg0j, hg0a⟩ := hE C
    obtain ⟨D, g1, hg1i, hg1s, hg1d⟩ := hD D0 hg0a
    have hgi : (g0 ≫ g1).hom.IsIntegral := by
      rw [CommRingCat.hom_comp]; exact RingHom.IsIntegral.trans _ _ hg0i hg1i
    refine ⟨D, g0 ≫ g1, hgi, SpS.comp (spS_of_integral_injective g0 hg0i hg0j) hg1s,
      p1 c (g0 ≫ g1) hc (p5 _ hgi), ?_⟩
    intro r hr
    have := hr
    obtain ⟨hdom, haic⟩ := hg1d r
    let o : D ⟶ CommRingCat.of (Localization.AtPrime r) := CommRingCat.ofHom (algebraMap D _)
    have ho : AlgRes o := p6 D (Localization.AtPrime r) r.primeCompl
    refine ⟨CommRingCat.of (Localization.AtPrime r), o, IsLocalRing.maximalIdeal _,
      hL D (Localization.AtPrime r) r.primeCompl, inferInstance,
      IsLocalization.AtPrime.comap_maximalIdeal _ r, ?_⟩
    haveI : IsDomain (CommRingCat.of (Localization.AtPrime r)) := hdom
    haveI : IsLocalRing (CommRingCat.of (Localization.AtPrime r)) :=
      inferInstanceAs (IsLocalRing (Localization.AtPrime r))
    exact hU H q i h hq hA hX hIE hloc _ (c ≫ (g0 ≫ g1) ≫ o) haic
      (p1 c _ hc (p1 _ o (p5 _ hgi) ho))
end LateralTheory.E.ULAPf
