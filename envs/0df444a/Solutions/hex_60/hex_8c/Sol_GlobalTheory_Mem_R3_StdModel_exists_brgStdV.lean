-- Prove2me | solution 1 for GlobalTheory.Mem.R3.StdModel.exists_brgStdV
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:24:06.259677+00:00
-- url     : https://prove2.me/submissions/54b3fe42-9464-4051-b31a-a57f0b9a5015

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_2c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyCongOne
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Definitions.hex_e7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoefDualPair
import Definitions.hex_48.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoeffBlockAct
import Definitions.hex_e7.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsWtOfParUnique
import Theorems.hex_3a.hex_64.Thm_Formalism_L2_Col_mtKOk
import Theorems.hex_dc.hex_38.Thm_GlobalTheory_CoefModel_exists_coef_lift
import Theorems.hex_cf.hex_e0.Thm_GlobalTheory_Mem_Col2_PtExist_mem_uad_iff
import Theorems.hex_07.hex_3c.Thm_GlobalTheory_Mem_ColAd_swapAE_sig
import Theorems.hex_cd.hex_65.Thm_GlobalTheory_Mem_Pre_V_posDef
import Theorems.hex_20.hex_b4.Thm_GlobalTheory_Mem_R3_StdModel_gram_V
import Theorems.hex_ed.hex_e3.Thm_GlobalTheory_Mem_R3_StdModel_lamLdef_eq
import Theorems.hex_71.hex_7b.Thm_GlobalTheory_Mem_R3_StdModel_matEq_unique
import Theorems.hex_51.hex_34.Thm_GlobalTheory_Mem_R3_StdModel_transport
import Theorems.hex_9c.hex_02.Thm_GlobalTheory_UnitarySplit_finHom_mem
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 4000000

section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.TopStep Matrix
open Formalism.L2.Theta Formalism.MainNotions.StandardLattice GlobalTheory.Mem.Th Filter Topology
open Formalism.IndefR.Lev (finE swapAE EAf)
open scoped TensorProduct
namespace GlobalTheory.Mem.ColAd
section Comp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (θ : InfF D) (V : HSp D) {n : ℕ} (hn : V.rank = n) {ι : Type} (t : ι ≃ D.what₂.Tau)
variable {V}
theorem JR_one (hG : V.gram = 1) (A : Type) [CommRing A] [Algebra D.host.F A] : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.JR (F := D.host.F) A V.gram = 1 := by
  rw [hG, Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.JR, Matrix.map_one _ (map_zero _) (map_one _)]
end Comp
end GlobalTheory.Mem.ColAd
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.TopStep Matrix
open Formalism.L2.Theta Formalism.MainNotions.StandardLattice GlobalTheory.Mem.Th Filter Topology
open Formalism.IndefR.Lev (finE swapAE EAf)
open scoped TensorProduct
namespace GlobalTheory.Mem.ColAd
section Comp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (θ : InfF D) (V : HSp D) {n : ℕ} (hn : V.rank = n) {ι : Type} (t : ι ≃ D.what₂.Tau)
variable {V}
theorem finN_mem (hG : V.gram = 1) (g : GA D V) : finN V hn g ∈ UAd D.sp.cm n := by
  subst hn
  have h : Formalism.UG.cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR _ D.sp.cm.sig) (finHom V g).1 * Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.JR _ V.gram * (finHom V g).1 =
      Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.JR _ V.gram := GlobalTheory.UnitarySplit.finHom_mem V g
  rw [JR_one hG, mul_one] at h
  have h2 := congrArg (fun M => Matrix.map M (swapAE D)) h
  simp only [Matrix.map_mul] at h2
  rw [PtExist.mem_uad_iff, ← Matrix.map_one (swapAE D) (map_zero _) (map_one _), ← h2]
  congr 1
  exact Matrix.ext fun i j => (swapAE_sig _).symm
end Comp
end GlobalTheory.Mem.ColAd
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Col Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev
open GlobalTheory.Mem GlobalTheory.Mem.Col2
open scoped TensorProduct
namespace GlobalTheory.Mem.R3.StdModel
section Rec
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem exists_matEq {D : D7} (V : HSp D) {n : ℕ} (hn : V.rank = n) (hG : V.gram = 1) (h : Bridge.Gf V) :
    ∃ x : UAd D.sp.cm n, R3.MatEq (R3.matIn V 1 h) (x : GL (Fin n) _) := by
  obtain ⟨_, g, rfl⟩ := h
  refine ⟨⟨_, GlobalTheory.Mem.ColAd.finN_mem hn hG g⟩, ?_⟩
  subst hn
  refine ⟨rfl, fun i j i' j' a b => ?_⟩
  obtain rfl := Fin.ext a
  obtain rfl := Fin.ext b
  unfold R3.matIn
  rw [mul_one]
  rfl
end Rec
end GlobalTheory.Mem.R3.StdModel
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
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Col Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev
open GlobalTheory.Mem GlobalTheory.Mem.Col2
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.StdModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (X : Stages) {px : PreX X.B.toPre} (I : ColIn X.B px) (hX : X.B.fields.Ok) (U : Set I.ι) (Xg : Finset (Gc X.B px → X.B.LL))
  (tr : TrI X.B px)
set_option maxHeartbeats 4000000
theorem solution (hI : I.Ok) (L : Formalism.IndefR.Links.LevCh X.toD7 (TupU I U)) (i : Fin X.toD7.R.m) (hβ : L.βV i = 1) :
    ∃ cV : CoefA (Vc X.toD7 i), cV.Is ∧ ∃ jL, BrgStdV X I hX U Xg tr L i cV jL := by
  obtain ⟨cV, c0, hIs, hT, -⟩ := GlobalTheory.CoefModel.exists_coef_lift X.toD7 i (X.B.V_posDef _ (by omega) i.2)
  have hr : (Vc X.toD7 i).rank = X.B.R.nV := X.toD7.sp.V_rank _ (by omega) i.2
  obtain ⟨c, hc, hli⟩ := transport (W := cV.W) (K := X.toD7.what₂.LL) (E := X.toD7.host.E) (ι' := X.toD7.what₂.Tau) X.toD7.what₂.embLL hr _
    (X.B.wts.lamV ((i : ℕ) + 1)) (fun τ a a' e => lamLdef_eq X ((i : ℕ) + 1) (by omega) i.2 τ a a' e)
    (fun l => rhoVr (labLL X.toD7) l) c0 hT.2.1 (Bridge.IsRatMat (Vc X.toD7 i)) (fun γ v => cV.coef.ρ γ v) hT.1
  choose x hx using exists_matEq (D := X.toD7) (Vc X.toD7 i) hr (gram_V X I hI i)
  refine ⟨cV, hIs, fun t f h => c ((((mtKGSD (Pr := X.B.primes px) X.B.wts I.Ch I.sel t.1 ((i : ℕ) + 1)).res
    (mtKOk _ _ _ _ hX _)).symm f).1 (decoPt (F := X.toD7.host.F) (E := X.toD7.host.E) X.toD7.sp.cm X.B.R.nV ∅ (rowSG (X.B.primes px) I.sel t.1) (QuotientGroup.mk (x h)))), ?_⟩
  unfold BrgStdV StdSide
  rw [hβ]
  refine ⟨c, hc, ?_, hli, X.toD7.sp.cm, fun h => ⟨x h, hx h⟩⟩
  intro hc' t φ h y hm
  obtain rfl : x h = y := Subtype.ext (matEq_unique (hx h) hm)
  exact congrArg (fun g : (mtKGSD (Pr := X.B.primes px) X.B.wts I.Ch I.sel t.1 ((i : ℕ) + 1)).EqFun => c (g.1 _))
    (LinearEquiv.symm_apply_apply _ φ.2)
