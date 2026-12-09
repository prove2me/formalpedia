-- Prove2me | solution 1 for GlobalTheory.RedPt0Pend.mem_localization_delAtr_of_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T00:03:50.348667+00:00
-- url     : https://prove2.me/submissions/df357bb7-7bfb-4024-aab5-b0b51a070567

import Mathlib
import Definitions.hex_82.hex_14.Def_Formalism_LocalToGlobal_HilbertRowConditions_RowPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_98.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NfAllSmulReB
import Definitions.hex_69.hex_52.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExistsOnOfPosDef
import Definitions.hex_8e.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_MulLatMulLat
import Definitions.hex_22.hex_10.Def_Formalism_LocalToGlobal_Columns_TiedValBwG
import Definitions.hex_e5.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FnOfMapInjective
import Definitions.hex_b9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ClassLatticeSelfDual
import Definitions.hex_72.hex_74.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIsLocBasisClsP
import Definitions.hex_bd.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CoMTSOfGaInv
import Definitions.hex_9e.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PtCoMemIntSpan
import Definitions.hex_17.hex_be.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPtEmbOfCoordInt
import Definitions.hex_4b.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIntegralPendingObjectSymmetricFormsLevel
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_f2.hex_1b.Thm_Formalism_L2_Col_mem_localization_iff_forall_localBasis_of_valuation
import Theorems.hex_15.hex_20.Thm_Formalism_L2_Col_vl_coord
import Theorems.hex_0c.hex_bb.Thm_Formalism_L2_Forms_fnInv_fnOf
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Forms
open GlobalTheory GlobalTheory.RedPt0Pend
open Formalism.L2.DIV Formalism.L2.Col
namespace GlobalTheory.RedPt0Pend
theorem _root_.solution {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] (Pl : Rows.Places K)
    (pw : Pl.Pl → HeightOneSpectrum (𝓞 K))
    (hval : ∀ w (x : K), x ≠ 0 → Pl.val w x = ((vAdd (pw w) x : ℤ) : WithTop ℤ))
    {ι : Type} [Fintype ι] {n : ℕ} (emb : ι → E →+* K) (s : K →+* ℂ) (eT : ι → E →+* ℂ)
    (he : embAt s emb = eT) (J : Matrix (Fin n) (Fin n) E)
    (lam lam' : ι → DomWeight n) (hn : ∀ τ, (lam τ).natW = (lam' τ).natW)
    (M : Submodule (𝓞 E) (Fin n → E)) (hM : Submodule.IsLattice E M) (F : VV K lam) (w : Pl.Pl) (B : GL (Fin n) E)
    (hB : IsLocBasis (Pl.resChar w) (M : Set (Fin n → E)) B)
    (h : Formalism.L2.Forms.fnInv (gramC J eT) (shiftOf lam) (atInf eT (B : Matrix (Fin n) (Fin n) E)⁻¹)
      (fnOf (gramC J eT) (shiftOf lam) 1 (MvPolynomial.map s F.1)) ∈ vlIntSpan s Pl w lam') :
    F ∈ Formalism.HermitianLatticesTheory.localization₂ (pw w).asIdeal (delAtr emb lam M) := by
  subst he
  have e := vl_coord emb s J lam B F
  have e' : fnOf (gramC J (embAt s emb)) (shiftOf lam) 1 (MvPolynomial.map s F.1) = evV emb J lam s F := rfl
  rw [e', e, ← Matrix.coe_units_inv, Formalism.L2.Forms.fnInv_fnOf _ _ (atInf (embAt s emb) ((B⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E))
    (fun τ => Matrix.isUnits_det_units (Matrix.GeneralLinearGroup.map (embAt s emb τ) B⁻¹))] at h
  exact (mem_localization_iff_forall_localBasis_of_valuation Pl pw hval emb s w J lam lam' hn (fun _ => M) (fun _ => hM) F (fun _ => B) (fun _ => hB)).2
    ⟨_, h, e⟩
end GlobalTheory.RedPt0Pend
