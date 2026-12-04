-- Prove2me | solution 1 for GlobalTheory.PosOneData.exists_list
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:54:15.99749+00:00
-- url     : https://prove2.me/submissions/0290fb32-65d2-436d-aa1b-bcab2c379fe3

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_15.hex_2e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GSplit
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_1d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocallyCompactSecondCountableT2
import Definitions.hex_56.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsNormEqOfNcardPlacesOver
import Definitions.hex_5f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ObjOnNarrowOfObjectsExist
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_23.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyBesselPeriodPositionOneData
import Theorems.hex_58.hex_40.Thm_Formalism_HC_An_Induces_unique
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b7.hex_4c.Thm_GlobalTheory_IdemModTwo_SplitAt_unique
import Theorems.hex_e0.hex_6b.Thm_GlobalTheory_IdemModTwo_isSplitIdem_iff
import Theorems.hex_69.hex_fa.Thm_GlobalTheory_IdemModTwo_pl_mul_pl
import Theorems.hex_b8.hex_91.Thm_GlobalTheory_IdemPrime_exists_isIdemAt
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_11.hex_e2.Thm_GlobalTheory_MovedIdem_exists_isIdemAt
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PosOneData
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData
variable {D : D7}
open Formalism.L2.Col Formalism.L2.NTheta GlobalTheory.IdemModTwo
namespace GlobalTheory.PosOneData
theorem _root_.solution (S : AE D → Prop) (N : ℕ) (hN : N ≠ 0)
    (h1 : ∀ e P, IsIdemAt e P → S e → (N : 𝓞 D.host.E) ∈ P.asIdeal) (h2 : ∀ e, IsSplitIdem D e → S e → ¬ S (cA D e)) :
    ∃ (n : ℕ) (ε : Fin n → AE D), (∀ a, IsSplitIdem D (ε a)) ∧
      (∀ a b, a ≠ b → (ε a + cA D (ε a)) * (ε b + cA D (ε b)) = 0) ∧
      ∀ e, IsSplitIdem D e → ((∃ a, ε a = e) ↔ S e) := by
  let T : Type := {e : AE D // IsSplitIdem D e ∧ S e}
  choose v hv using fun e : T => (isSplitIdem_iff e.1).1 e.2.1
  have hinj : Function.Injective v := fun a b hab => by
    rcases (hv a).unique (hab ▸ hv b) with h | h
    · exact Subtype.ext h.symm
    · exact absurd (h ▸ a.2.2) (h2 _ b.2.1 b.2.2)
  have hI : Ideal.span {(N : 𝓞 D.host.F)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hN
  have hfin : Finite T := by
    have := (Ideal.finite_factors hI).to_subtype
    refine Finite.of_injective
      (fun e : T => (⟨v e, ?_⟩ : {w : HeightOneSpectrum (𝓞 D.host.F) | w.asIdeal ∣ Ideal.span {(N : 𝓞 D.host.F)}}))
      fun a b hab => hinj (congrArg Subtype.val hab)
    obtain ⟨P, hP, hPv⟩ := GlobalTheory.IdemPrime.exists_isIdemAt D _ _ (hv e)
    refine Ideal.dvd_span_singleton.2 ?_
    rw [← hPv, Ideal.mem_comap, map_natCast]
    exact h1 _ P hP e.2.2
  obtain ⟨n, ⟨q⟩⟩ := Finite.exists_equiv_fin T
  refine ⟨n, fun a => (q.symm a).1, fun a => (q.symm a).2.1, fun a b hab => ?_, fun e he => ⟨?_, fun h => ?_⟩⟩
  · rw [(hv _).2.2, (hv _).2.2]
    exact pl_mul_pl fun h => hab (q.symm.injective (hinj h))
  · rintro ⟨a, rfl⟩
    exact (q.symm a).2.2
  · exact ⟨q ⟨e, he, h⟩, congrArg Subtype.val (q.symm_apply_apply _)⟩
end GlobalTheory.PosOneData
