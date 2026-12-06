-- Prove2me | solution 1 for GlobalTheory.SeeConjGroup.Bwd.k2cong_of_unipSym
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:16:16.99869+00:00
-- url     : https://prove2.me/submissions/78a8e695-c0dd-4d56-8f74-751663edbcae

import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiagGLConjApply
import Definitions.hex_c9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelPlacesNotIsConjPlaceRealDat
import Definitions.hex_1d.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_36.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BSlotD
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NatCastKPZero
import Definitions.hex_f1.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianFormDualFlagEqReducedFrameCoordinatesStatement
import Definitions.hex_58.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemSpanAddSmulLatticeOfFrameCoeffsZmodStatement
import Definitions.hex_49.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ResidueCoordinatesInFrameLinearStabiliserStatement
import Definitions.hex_bf.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalFrameHermitianIdeal
import Theorems.hex_e3.hex_49.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_inv
import Theorems.hex_5b.hex_d2.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_sub_mv
import Theorems.hex_38.hex_7d.Thm_Formalism_L2_SG_Pf_unitaryCongruence_hA_int
import Theorems.hex_22.hex_e5.Thm_Formalism_L2_SG_Pf_unitaryCongruence_sigA_mem
import Theorems.hex_e7.hex_80.Thm_GlobalTheory_SeeConjGroup_Bwd_Tab_all
import Theorems.hex_2b.hex_aa.Thm_GlobalTheory_SeeConjGroup_Bwd_cong_of_pairs
import Theorems.hex_ea.hex_d9.Thm_GlobalTheory_SeeConjGroup_Bwd_inv_unip
import Theorems.hex_5d.hex_af.Thm_GlobalTheory_SeeConjGroup_Bwd_rank_Y
import Theorems.hex_88.hex_c3.Thm_GlobalTheory_SeeConjGroup_Bwd_sig_adj
import Theorems.hex_c9.hex_82.Thm_GlobalTheory_SeeConjGroup_Bwd_tab_loc
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
namespace Formalism.IndefR.Links
attribute [local instance] HMod.nH HMod.iH HMod.fH
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
attribute [local instance] CoefA.nW CoefA.iW CoefA.fW
section Spaces
open Formalism.IndefR.Lev
end Spaces
end Formalism.IndefR.Links
end
end
section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Fin
variable {κ : Type} [CommRing κ] {n : ℕ}
end Fin
end Formalism.L2.DIV
end
end
section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Fin
variable {κ : Type} [CommRing κ] {n : ℕ}
end Fin
end Formalism.L2.DIV
end
end
section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Lev
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
  {LL : Type} [CommRing LL]
variable {hc : CMData F E} {J : Matrix (Fin n) (Fin n) E} {β : GL (Fin n) (E ⊗[F] Af F)} {D : LevDat E LL n}
end Lev
end Formalism.L2.DIV
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
open GlobalTheory.SeeConjGroup Formalism.L2.SG.HidaSetting
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.SeeConjGroup GlobalTheory.SeeConjGroup.Bwd
open Formalism.L2.SG.Pf.BunEx.Unip Formalism.L2.SG.Pf.unitaryCongruence
variable {D : D7}
theorem solution : ∀ {D : D7} (g : ℕ) (e0 f0 : Fin D.R.rS → VA (II D)) (z0 : VA (II D)) (bw bwd : Fin D.R.k → VA (II D)) (ew : EAf D), Formalism.L2.SG.Pf.BunEx.Unip.FH (II D) g e0 f0 z0 bw bwd ew → ∀ (β : GL (Fin (Yc D 0).rank) (EAf D)) (Pg : Finset (Pl D.host.E)), IsFrame β (II D).L → (∀ PP ∈ Pg, ∃ w : Bool, LocAt g e0 f0 z0 bw bwd ew β PP w) → (∀ (c : EAf D) (hc : c ∈ Formalism.L2.Herm.intAf D.host.F D.host.E) (hc' : sigA (II D) c ∈ Formalism.L2.Herm.intAf D.host.F D.host.E), (∀ PP ∈ Pg, resS D.host.F PP ⟨c, hc⟩ = 0 ∧ resS D.host.F PP ⟨sigA (II D) c, hc'⟩ = 0) → ZMod' (II D) g c) → ∀ (x : (II D).Gf) (M : GL (Fin (Yc D 0).rank) (EAf D)), x ∈ (II D).Kset → (II D).fmat x = M.val → M ∈ St β → (∀ PP ∈ Pg, upperLeftBlock (r_le_Y (D := D) 0) (redFn β PP M) ∈ unipSym (kP PP) D.R.r D.R.rS D.R.k) → K2cong (II D) g e0 z0 bw x := by
  intro D g e0 f0 z0 bw bwd ew h β Pg hβ hloc hZ x M hx hxM hM hu
  have hxM' : (II D).fmat x⁻¹ = (M⁻¹).val := by
    have e : x.1 = M := Units.ext hxM
    show (x.1⁻¹).val = _
    rw [e]
    rfl
  have hu' : ∀ PP ∈ Pg, upperLeftBlock (r_le_Y (D := D) 0) (redFn β PP M⁻¹) ∈ unipSym (kP PP) D.R.r D.R.rS D.R.k := by
    intro PP hP
    rw [redFn_inv hM]
    exact inv_unip (rank_Y D) _ _ (hu PP hP)
  refine cong_of_pairs h hx (fun t s => ∀ u : Pl D.host.E × (II D).Gf, (u.1 ∈ Pg ∧ (u.2 = x ∨ u.2 = x⁻¹)) →
    ZD D u.1 (hA (II D) t (((II D).fmat u.2 - 1) *ᵥ s))) ?_ (Tab.all _ _ _ _ _ _ _ ?_)
  · intro t ht s hs h1 h2
    have hi := hA_int (II D) ht (K_sub_mv (II D) hx hs)
    refine hZ _ hi (sigA_mem (II D) hi) fun PP hP => ⟨h1 (PP, x) ⟨hP, Or.inl rfl⟩ _, ?_⟩
    have h3 : ZD D PP (hA (II D) s (((II D).fmat x⁻¹ - 1) *ᵥ t)) := h2 (PP, x⁻¹) ⟨hP, Or.inr rfl⟩
    rw [← sig_adj] at h3
    exact h3 _
  · rintro ⟨PP, y⟩ ⟨hP, hy⟩
    obtain ⟨w, hw⟩ := hloc PP hP
    rcases hy with rfl | rfl
    · exact tab_loc h hβ hw hx hxM hM (hu PP hP)
    · exact tab_loc h hβ hw (K_inv (II D) hx) hxM' (Subgroup.inv_mem _ hM) (hu' PP hP)
