-- Prove2me | solution 1 for GlobalTheory.SignsAtTypePrimes.signsAtG
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:56:36.336506+00:00
-- url     : https://prove2.me/submissions/c3e4779c-5a07-4b06-b379-ff83b4a7da4a

import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_42.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardAddCharPlaceIdempotentDivPrime
import Definitions.hex_5a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnCharacterReductionEqExp
import Definitions.hex_11.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockVectorsKilledHeisenbergAverageIsotropic
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotent
import Definitions.hex_9b.hex_b8.Def_Formalism_LocalToGlobal_Divisibility_PsiWeilOfAbsNorm
import Definitions.hex_0a.hex_92.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_SignsG
import Definitions.hex_21.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ParabolicCharacterEqProdSuperdiagonalSum
import Theorems.hex_e3.hex_cf.Thm_Formalism_L2_DIV_LvlTie_eC_eq
import Theorems.hex_e5.hex_2b.Thm_Formalism_L2_DIV_psiWeil_iff
import Theorems.hex_cc.hex_6b.Thm_Formalism_L2_DIV_res_unique
import Theorems.hex_1a.hex_a7.Thm_GlobalTheory_SignsAtTypePrimes_core
import Theorems.hex_a7.hex_51.Thm_GlobalTheory_SignsAtTypePrimes_parabolicCharacter_eq_prod_superdiagonalSum
import Theorems.hex_83.hex_88.Thm_GlobalTheory_SignsAtTypePrimes_supSum_map
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
namespace GlobalTheory.SignsAtTypePrimes
variable {D : D7}
theorem factor (ψ : AddChar (AF D.host.F) ℂ) (hψ : IsStdChar D ψ (-1)) (k : Fin 2) {PP PP' : Pl D.host.E}
    (h : PP = PP') (res : kP PP ≃+* ZMod (D.host.g k)) (iso : ZMod (D.host.g k) ≃+* kP PP')
    (χ : AddChar (kP PP) D.what₂.LL) (hχ : ∀ c, D.what₂.embLL (χ c) = psiTxt D res c) (hχ1 : χ ≠ 1) {e : AE D}
    (he : Formalism.L2.NTheta.IsIdemAt e PP') (s : ZMod (D.host.g k)) :
    D.what₂.embLL (χ (res.symm s)) = Formalism.IndefR.Mi.psiAt ψ e
      (((Ideal.absNorm PP'.asIdeal : ℕ) : D.host.E)⁻¹ * ((Formalism.IndefR.Mi.liftRes PP' (iso s) : 𝓞 D.host.E) : D.host.E)) := by
  subst h
  have hi : iso = res.symm := by
    have h1 := res_unique iso.symm res
    rw [← h1, RingEquiv.symm_symm]
  subst hi
  exact core ψ hψ k res χ hχ hχ1 he (res.symm s)
end GlobalTheory.SignsAtTypePrimes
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.SignsAtTypePrimes
theorem solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A) (cG : G0 R.Pg D.R.r ≃* G0g D.nd), IsStdChar D R.ψ (-1) → PsiPPTie D F.P0 F.ψ0 F.P1 F.ψ1 (R.eG.trans cG) → (∃ (plg : (Σ k : Fin 2, D.nd.PlG k) ≃ R.Pg) (iso : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), ZMod (D.host.g kv.1) ≃+* kP (plg kv).1), (∀ kv, ((plg kv : R.Pg) : Pl D.host.E) = D.naut.plGw kv.1 kv.2) ∧ (∀ kv, R.C.P.Div kv.1 (plg kv).1) ∧ ∀ g kv, R.eG g (plg kv) = Formalism.UG.bc (iso kv : ZMod (D.host.g kv.1) →+* kP (plg kv).1) ((R.eG.trans cG) g kv)) → Mi.SignsAtG R F := by
  intro D G _ _ Pl0 T A Ks _ _ _ R F cG hψ hT hplg
  obtain ⟨plg, iso, hpl, -, heG⟩ := hplg
  obtain ⟨Pg, pl, res, ψ, eC, hL, hW⟩ := hT
  have hχ := (psiWeil_iff D Pg pl res ψ).1 hW
  intro e he u
  have hu : eC u ∈ (Formalism.L2.DIV.P0 Pg D.R.r ψ).H := (hL.p0 u).1 u.2
  rw [hL.chi0 u hu, parabolicCharacter_eq_prod_superdiagonalSum, map_prod, ← Equiv.prod_comp pl, ← Equiv.prod_comp plg]
  refine Finset.prod_congr rfl fun kv _ => ?_
  rw [hL.eC_eq (u : G) kv, heG (u : G) kv]
  have e1 : ((Matrix.GeneralLinearGroup.map (res kv).symm.toRingHom ((R.eG.trans cG) (u : G) kv) :
      GL (Fin D.R.r) (kP (pl kv).1)) : Matrix (Fin D.R.r) (Fin D.R.r) (kP (pl kv).1)) =
      ((((R.eG.trans cG) (u : G) kv) : GL (Fin D.R.r) (ZMod (D.host.g kv.1))) :
        Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g kv.1))).map (res kv).symm.toRingHom := rfl
  have e2 : ((Formalism.UG.bc (iso kv : ZMod (D.host.g kv.1) →+* kP (plg kv).1) ((R.eG.trans cG) (u : G) kv) :
      GL (Fin D.R.r) (kP (plg kv).1)) : Matrix (Fin D.R.r) (Fin D.R.r) (kP (plg kv).1)) =
      ((((R.eG.trans cG) (u : G) kv) : GL (Fin D.R.r) (ZMod (D.host.g kv.1))) :
        Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g kv.1))).map (iso kv : ZMod (D.host.g kv.1) →+* kP (plg kv).1) := rfl
  rw [e1, e2, supSum_map, supSum_map]
  exact factor R.ψ hψ kv.1 ((hL.place kv).trans (hpl kv).symm) (res kv) (iso kv) (ψ (pl kv).1) (hχ kv)
    (hL.gen _ (pl kv).2) (he (plg kv)) _
