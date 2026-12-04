-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.StabilizerQuotient.count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:16:35.359152+00:00
-- url     : https://prove2.me/submissions/bf5df73d-b2a6-474d-b657-05932ef3e768

import Mathlib
import Definitions.hex_04.hex_a9.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_FiniteRepSetOfOrtho
import Definitions.hex_05.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_PerpendicularDefinitionHolds
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_ca.hex_5e.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_UnimodularOfMemGenusOrtho
import Definitions.hex_b5.hex_62.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_InvMemLocROfUnimod
import Definitions.hex_3a.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenusMassPosOfMassLowerBound
import Definitions.hex_5b.hex_f8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_TransMemUnipotentIntegral
import Definitions.hex_d0.hex_fe.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AutLzFinite
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_c3.hex_85.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittExtensionTheorem
import Definitions.hex_4d.hex_a5.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeRowsLift
import Definitions.hex_6d.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_37.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LocalUnimodularHolds
import Definitions.hex_9f.hex_63.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_IsometryFixFlagAnisotropicVectorOfFixFrame
import Theorems.hex_3e.hex_93.Thm_Formalism_L2_SG_Pf_Cnt_StabilizerQuotient_mem_nOrb_self
import Theorems.hex_0a.hex_80.Thm_Formalism_L2_SG_Pf_Cnt_StabilizerQuotient_qAct_apply
import Theorems.hex_5c.hex_ba.Thm_Formalism_L2_SG_Pf_Cnt_StabilizerQuotient_qHom_mk
import Theorems.hex_ce.hex_0b.Thm_Formalism_L2_SG_Pf_Cnt_StabilizerQuotient_card_stab_q
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_4c.hex_ce.Thm_Formalism_HermitianLattices_Ext_L3_sum_inv_card_stab
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.StabilizerQuotient
variable {H X : Type*} [Group H] [MulAction H X]
variable (N : Subgroup H) [hN : N.Normal] (A : Set X) (hA : ∀ h : H, ∀ x ∈ A, h • x ∈ A)
  (hfree : ∀ n ∈ N, ∀ x ∈ A, n • x = x → n = 1)
include hA hfree
namespace Formalism.L2.SG.Pf.Cnt.StabilizerQuotient
theorem _root_.solution [Finite (H ⧸ N)] (T : Finset X) (hTA : ∀ t ∈ T, t ∈ A)
    (hT : ∀ x ∈ A, ∃! t, t ∈ T ∧ ∃ h : H, h • t = x) :
    (nOrbs N A).Finite ∧
    ((nOrbs N A).ncard : ℝ) / (Nat.card (H ⧸ N) : ℝ) =
      ∑ t ∈ T, ((Nat.card (MulAction.stabilizer H t) : ℕ) : ℝ)⁻¹ := by
  letI := MulAction.compHom (nOrbs N A) (qHom N A hA)
  have hsm : ∀ (h : H) (x : X) (hx : x ∈ A),
      ((h : H ⧸ N) • (⟨nOrb N A x, x, hx, rfl⟩ : nOrbs N A)).1 = nOrb N A (h • x) := by
    intro h x hx
    show (qHom N A hA (h : H ⧸ N) _).1 = _
    rw [qHom_mk]
    exact qAct_apply N A hA h x hx
  let O : T → nOrbs N A := fun t => ⟨nOrb N A t.1, t.1, hTA _ t.2, rfl⟩
  have hsurj : ∀ P : nOrbs N A, ∃ t : T, ∃ g : H ⧸ N, g • O t = P := by
    rintro ⟨P, x, hx, rfl⟩
    obtain ⟨t, ⟨htT, h, rfl⟩, -⟩ := hT x hx
    exact ⟨⟨t, htT⟩, h, Subtype.ext (hsm h t (hTA t htT))⟩
  have hfin : Finite (nOrbs N A) :=
    Finite.of_surjective (fun p : T × (H ⧸ N) => p.2 • O p.1) (fun P => by
      obtain ⟨t, g, e⟩ := hsurj P
      exact ⟨(t, g), e⟩)
  have hrel : ∀ (t1 t2 : T) (g : H ⧸ N), g • O t1 = O t2 → t1 = t2 := by
    intro t1 t2 g e
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective g
    have e' := congrArg Subtype.val e
    rw [hsm h _ (hTA _ t1.2)] at e'
    have hmem : t2.1 ∈ nOrb N A (h • t1.1) := by
      rw [e']
      exact mem_nOrb_self N A hA (hTA _ t2.2)
    obtain ⟨-, n, -, hn⟩ := hmem
    obtain ⟨t, -, huniq⟩ := hT t2.1 (hTA _ t2.2)
    have h1 := huniq t1.1 ⟨t1.2, n * h, by rw [mul_smul, hn]⟩
    have h2 := huniq t2.1 ⟨t2.2, 1, one_smul _ _⟩
    exact Subtype.ext (h1.trans h2.symm)
  have hOinj : Function.Injective O := fun t1 t2 e => hrel t1 t2 1 (by rw [one_smul]; exact e)
  haveI := hfin
  have key := Formalism.HermitianLattices.Ext.L3.sum_inv_card_stab (G := H ⧸ N) (X := nOrbs N A) Set.univ
    (fun _ _ _ => Set.mem_univ _) (Finset.univ.image O) (fun _ _ => Set.mem_univ _) (by
      intro P _
      obtain ⟨t, g, e⟩ := hsurj P
      refine ⟨O t, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), g, e⟩, ?_⟩
      rintro Q ⟨hQ, g', e'⟩
      obtain ⟨t', -, rfl⟩ := Finset.mem_image.1 hQ
      have h3 : (g⁻¹ * g') • O t' = O t := by rw [mul_smul, e', ← e, inv_smul_smul]
      rw [hrel t' t _ h3])
  refine ⟨Set.finite_coe_iff.mp hfin, ?_⟩
  rw [Finset.sum_image (fun t1 _ t2 _ e => hOinj e)] at key
  rw [← Nat.card_coe_set_eq, ← Finset.sum_coe_sort T]
  have hc : Nat.card (Set.univ : Set (nOrbs N A)) = Nat.card (nOrbs N A) :=
    Nat.card_congr (Equiv.Set.univ _)
  rw [hc] at key
  rw [key]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [card_stab_q N A hA hfree t.1 (hTA _ t.2)]
end Formalism.L2.SG.Pf.Cnt.StabilizerQuotient
