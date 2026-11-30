-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.Br.realised_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:13:25.261133+00:00
-- url     : https://prove2.me/submissions/2a017128-700d-4517-9c37-1b57af191ce6

import Definitions.hex_17.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThmELiftAtOf
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_0e.hex_53.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinrankEqOneOfBijective
import Definitions.hex_29.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_PhiItSmul
import Definitions.hex_2b.hex_4e.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusCocycleOfRhoData
import Definitions.hex_a2.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_RealExtOfExact
import Definitions.hex_07.hex_40.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcParametersShiftInvariant
import Definitions.hex_22.hex_2a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingEveryOrdering
import Theorems.hex_23.hex_d3.Thm_Formalism_MainNotions_WachCoordinates_Br_baseIdOf_full
import Theorems.hex_c4.hex_99.Thm_Formalism_MainNotions_WachCoordinates_Br_baseIdOf_inj
import Theorems.hex_57.hex_11.Thm_Formalism_MainNotions_WachCoordinates_Br_card_DelF
import Theorems.hex_b1.hex_64.Thm_Formalism_MainNotions_WachCoordinates_Br_finalLat_of
import Theorems.hex_ea.hex_f9.Thm_Formalism_MainNotions_WachCoordinates_Br_ground_of
import Theorems.hex_b1.hex_c8.Thm_Formalism_MainNotions_WachCoordinates_Br_jumpsAtE_mono
import Theorems.hex_68.hex_13.Thm_Formalism_MainNotions_WachCoordinates_Br_kind_quot
import Theorems.hex_f6.hex_4c.Thm_Formalism_MainNotions_WachCoordinates_Br_not_isUnit_p
import Theorems.hex_39.hex_4a.Thm_Formalism_MainNotions_WachCoordinates_Br_p_ne_zero_of
import Theorems.hex_5c.hex_d8.Thm_Formalism_MainNotions_WachCoordinates_Br_primExt_of
import Theorems.hex_8a.hex_e3.Thm_Formalism_MainNotions_WachCoordinates_Br_primUnit_of
import Theorems.hex_15.hex_8e.Thm_Formalism_MainNotions_WachCoordinates_Br_rho_field
import Theorems.hex_1e.hex_21.Thm_Formalism_MainNotions_WachCoordinates_Br_ring_condition_of_delta_invariants
import Theorems.hex_ed.hex_2b.Thm_Formalism_MainNotions_WachCoordinates_Br_unram_of
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_33.hex_db.Thm_Formalism_WachCohomologyFacts_LaurentOrder_inj
import Theorems.hex_27.hex_61.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_card__of_df2f423a32e2
import Theorems.hex_f4.hex_67.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_ext_of__2f2a1b8498d1
import Theorems.hex_f2.hex_2a.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_lift_of__84af3c1802dd
import Theorems.hex_a0.hex_d4.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_wprimeCuts_of__a31ae5e8bf36


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
attribute [instance] BrData2.ksRing BrData2.ksAlg
variable [Fintype (K →ₐ[Qp] LL)]
namespace Formalism.MainNotions.WachCoordinates.Br
theorem _root_.solution {Cc : ℝ} (H : BrHyp2 W Cc) : Realised W := by
    intro T₁ T₂ F hG hc₁ hc₂ hon j Gp S η h ty cuts arcLen Mb₁ hb₁ Mb₂ hb₂ hC hK hJ hg hS hT hb1 hb2 _
    obtain ⟨e, he, hbk, hreal⟩ := H.real
    have h5 := H.five_le
    have hp2 : PD.p ≠ 2 := by omega
    have hR : Ring9 W := ring_condition_of_delta_invariants (H.P9 T₁ hc₁.2.2.2) H.s_one hp2 (unram_of H.unram)
    obtain ⟨D, P⟩ := hreal hR T₁ T₂ F hG hc₁ hc₂ hon j Gp S η h ty cuts arcLen hC hK hJ hg hS hT
    obtain ⟨-, -, hO, hD, -⟩ := hG
    have := hO
    have := hD
    obtain ⟨ϖ, eO, x, hϖ, hprim, hu⟩ :=
      ground_of hR H.s_one (by omega) H.valRing H.complete
    have hcard : IsUnit ((W.DelF.card : ℕ) : O) :=
      cardΔ_of (not_isUnit_p W H.valRing)
        (card_DelF H.s_one hp2 (unram_of H.unram) (H.P9 T₁ hc₁.2.2.2))
    have Q : LocalWachInputs W (baseIdOf hR) :=
      { s_one := H.s_one
        p_ne_two := hp2
        unram := unram_of H.unram
        P9 := H.P9
        P5 := H.P5
        P6 := H.P6
        tools := H.tools
        p_ne_zero := p_ne_zero_of W
        cardΔ := hcard
        inj := baseIdOf_inj hR
        full := baseIdOf_full hR }
    have hK₂ : ∀ i, JumpsAtE PD T₂ W.emb i ((ty i).win Gp S η) := fun i =>
      kind_quot H.hodge F hc₁ hc₂ hon (hK i)
    have hl₁ := finalLat_of Q hc₁.2.2.2 hC hg hS
      (fun i => jumpsAtE_mono (hK i) Set.subset_union_left) D.C₁
    have hl₂ := finalLat_of Q hc₂.2.2.2 hC hg hS
      (fun i => jumpsAtE_mono (hK₂ i) Set.subset_union_left) D.C₂
    have hunit := primUnit_of (baseIdOf_inj hR) (baseIdOf_full hR) he D.C₀ D.e₀ P.he₀
    refine ⟨{ I := baseIdOf hR, C₁ := D.C₁, C₂ := D.C₂, C₀ := D.C₀, h := D.h, e₀ := D.e₀, ϖ := ϖ,
              eO := eO, u := W.χΓ W.gam, x := x, Ks := D.Ks, Δ := D.Δ }, ?_⟩
    exact
      { irr := hϖ
        prim := hprim
        u_eq := hu
        lat₁ := hl₁
        lat₂ := hl₂
        unit := hunit
        rho := rho_field H.f1 H.f2 hc₁.2.2.2 h hJ (by omega) D.C₁ hl₁.prim.p5M (cutsOf hC) _ j _ _
        ext := fun κ hκ => by
          obtain ⟨R, hE, hses, hY, hrep⟩ :=
            ext_of' he H.hodge hbk hc₂.2.2.2 D.C₂ D.C₀ D.e₀ P.he₀ κ hκ
          exact ⟨R.ext hE, hrep, primExt_of Q H.hodge hC hS hK₂ R hE hses hY D.e₀
            (lift_of' H.unram H.s_one hp2 H.wr H.wx H.hodge R hE hcard hses hY (Mb₁ + hb₁) Mb₂ hb₂ hb2
              D.e₀ (fun i => by rw [hunit.N_eq i]; exact Submodule.mem_span_singleton_self _) hC)⟩
        wprime := wprimeCuts_of' H.unram H.s_one hp2 H.wr H.wx D.h hcard hc₁ hc₂ hon Mb₁ hb₁
          (Mb₂ + hb₂) hb1 hC
        arcs := P.arcs ϖ hϖ }
end Formalism.MainNotions.WachCoordinates.Br
