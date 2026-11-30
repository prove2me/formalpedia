-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.localIdx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:28:07.495106+00:00
-- url     : https://prove2.me/submissions/7c239903-e537-4788-9e7c-2fa390a7f327

import Definitions.hex_a1.hex_e8.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_GeneratorsLeRestrictedSpan
import Definitions.hex_c3.hex_a2.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsIrreducibleLocToCompl
import Definitions.hex_4c.hex_09.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IteratedWeightAtVanishingOrder
import Definitions.hex_09.hex_1c.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsCoeffOfMemSpan
import Definitions.hex_3a.hex_63.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IsLatticeOfAdmissible
import Definitions.hex_a8.hex_ac.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_VEtNonnegOfTied
import Definitions.hex_d5.hex_da.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_JWMggWMem
import Theorems.hex_d1.hex_e9.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_jW_MggW_mem
import Theorems.hex_42.hex_c1.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_AA_le_AAp
import Theorems.hex_cc.hex_ef.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Zl_le_Zm
import Theorems.hex_04.hex_86.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Zm_le_Np
import Theorems.hex_da.hex_62.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ep_nu_int
import Theorems.hex_b9.hex_07.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_generators_le_poleSpan
import Theorems.hex_f4.hex_19.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_generators_le_thetaSpan
import Theorems.hex_1a.hex_50.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_in64
import Theorems.hex_44.hex_b9.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_inLat_of
import Theorems.hex_14.hex_6f.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_jW_isBaseChange
import Theorems.hex_13.hex_c3.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ker_rhoN
import Theorems.hex_3d.hex_e6.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_len_Zm_le
import Theorems.hex_8d.hex_da.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_levelsQDesc
import Theorems.hex_59.hex_46.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_map_reduction_generators_eq
import Theorems.hex_98.hex_97.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_one_le_ep_of_curve
import Theorems.hex_e6.hex_3a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_quot_len_le
import Theorems.hex_04.hex_d9.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_quot_len_ne_top
import Theorems.hex_2e.hex_cf.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_reduced_generators_le
import Theorems.hex_93.hex_23.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_rhoN_mem
import Theorems.hex_be.hex_09.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_thetaSpan_le_integralForms
import Theorems.hex_bd.hex_8a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_unifO_irreducible
import Theorems.hex_0c.hex_44.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_unif_irreducible
import Theorems.hex_1a.hex_b7.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_zeroGenerators_le_thetaSpan
import Theorems.hex_08.hex_a1.Thm_Formalism_MainNotions_Gaps_T0_LocDat_InTie_toW
import Theorems.hex_b2.hex_3c.Thm_Formalism_MainNotions_Gaps_T0_LocDat_Ok_toW
import Theorems.hex_9a.hex_2a.Thm_Formalism_MainNotions_Gaps_T0_emb_mono
import Theorems.hex_8a.hex_32.Thm_Formalism_MainNotions_Gaps_T0_finDim_of_isLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable {X : PJ D B P j} {wL wF : WeightFamilies.Wt D j} {T : ℕ} (G : GlobalFamilyData X (addL wF wL T) wL wF)
  (la : HeightOneSpectrum (𝓞 B.KO))
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (Q : LocalPointData G la) (S : Scal B) (CRm c : ℝ) (e : ℕ) (νs cp : ℝ) (v : PtsG G la → ℝ) [Fintype (PtsG G la)]
    (hM : Submodule.IsLattice B.KO (B.Mlat j (addL wF wL T)))
    (hΘM : X.Theta S (addL wF wL T) wL wF T ≤ X.Msup (addL wF wL T))
    (hspK : Submodule.span B.KO (X.Thc S.sK (addL wF wL T) : Set (B.Cusp j (addL wF wL T))) = ⊤)
    (hT1 : 1 ≤ T) (hDT : WeightFamilies.dimY D j ≤ T)
    (hw : ∀ k, G.w k ∈ X.WWc S.sW wL) (hwM : ∀ k, G.w k ∈ B.Mlat j wL)
    (hth' : ∀ i, G.th' i ∈ X.Thc S.sF wF) (hth'M : ∀ i, G.th' i ∈ B.Mlat j wF)
    (hth0 : ∀ k, G.th0 k ∈ X.Thc S.s0 (X.wF0 wL wF)) (hth0M : ∀ k, G.th0 k ∈ B.Mlat j (X.wF0 wL wF))
    (hal : ∀ k, ∑ i, G.alz k i = a0 D j T)
    (hzc : ∀ k β, X.inc _ (G.zc k β) = (Formalism.MainNotions.Gaps.SizeBoundsAlt.zPoly X G.w (G.alz k) (G.th0 k)).coeff β)
    (hdet : ∃ φ : Fin G.rz → B.Cusp j (addL wF wL T) →ₗ[B.KO] B.KO, Formalism.MainNotions.Gaps.SizeBoundsAlt.detPoly φ G.zc ≠ 0)
    (hthK : ∀ i, ((G.th i : B.Mlat j (addL wF wL T)) : B.Cusp j (addL wF wL T)) ∈ X.Thc S.sK (addL wF wL T))
    (hsp : Submodule.span B.KO (Set.range fun i => ((G.th i : B.Mlat j (addL wF wL T)) : B.Cusp j (addL wF wL T))) ⊔
      WeightFamilies.MggK B CRm T c j (addL wF wL T) = ⊤)
    (hB : InBasis G la) (hC : Q.InCurve) (hTie : Q.InTie S)
    (hCM : Submodule.span (Kp X la G.N) ((fun F => emb X la G.N (X.inc (addL wF wL T) F)) ''
        (WeightFamilies.MggK B CRm T c j (addL wF wL T) : Set (B.Cusp j (addL wF wL T)))) ≤
      Submodule.span (Kp X la G.N)
        ({v | ∃ (al : Fin (WeightFamilies.dimY D j) → ℕ) (i : Fin G.del), ∑ i, al i < a0 D j T ∧
            v = secPow X la G.w al * sec X la G.w 0 ^ (T - ∑ i, al i) * emb X la G.N (X.inc wF (G.th' i))} ∪
         Set.range (zK G la)))
    (hcp : 0 ≤ cp) (hv : ∀ ζ, 0 ≤ v ζ) (hν : ∀ ζ, Q.nu S ζ ≤ νs + cp * v ζ) (he : (T : ℝ) * νs ≤ (e : ℝ))
    (hLB : Module.length (Op X la G.N) (↥(Q.AA T) ⧸ (firstLength_le_prime_bound G la T).comap (Q.AA T).subtype) ≤
      ((Nat.choose (T - 1) (WeightFamilies.dimY D j) * Q.Ila.toNat : ℕ) : ℕ∞))
    (hLP : Module.length (Op X la G.N) (↥(Q.AAp T (Q.mm S T e)) ⧸ (Q.AA T).comap (Q.AAp T (Q.mm S T e)).subtype) ≤
      ((Nat.choose (T - 1) (WeightFamilies.dimY D j) * ∑ᶠ ζ, Q.mm S T e ζ * fdeg ζ : ℕ) : ℕ∞))
    (U : Submodule (X.Kl la) ↥(T0.WL X (addL wF wL T) la)) :
    (Formalism.LatticeIndexTer.idx (X.Ol la) ↥(T0.WL X (addL wF wL T) la) (T0.MW X (addL wF wL T) la ⊓ U.restrictScalars (X.Ol la))
              (T0.ThW X S (addL wF wL T) wL wF T la ⊓ U.restrictScalars (X.Ol la)) : ℝ) ≤
      (e : ℝ) * (finrank (X.Kl la) U : ℝ) +
        (Nat.choose (T - 1) (WeightFamilies.dimY D j) : ℝ) *
          ((T : ℝ) * cp * ∑ ζ, ((ep (unifO X la G.N) ζ : ℝ) * (fdeg ζ : ℝ)) * v ζ) +
        (Nat.choose (T - 1) (WeightFamilies.dimY D j) : ℝ) * (Q.Ila.toNat : ℝ) +
        (Formalism.MainNotions.Gaps.SizeBoundsAlt.gaussC (B.Mlat j (addL wF wL T)) G.zc la : ℝ) +
        ((WeightFamilies.lenAt B la (WeightFamilies.Qm B CRm T c j (addL wF wL T) ⧸ Submodule.span (𝓞 B.KO)
          (Set.range fun i : Fin G.rq => (Submodule.Quotient.mk (G.th i) : WeightFamilies.Qm B CRm T c j (addL wF wL T))))).toNat : ℝ) := by
  have hLat := inLat_of X S (addL wF wL T) wL wF T la hM hΘM hspK
  have : FiniteDimensional (X.Kl la) ↥(T0.WL X (addL wF wL T) la) := T0.finDim_of_isLat _ hLat.1
  have hN1 := generators_le_thetaSpan G la S hΘM hw hth'
  have hZ1 := zeroGenerators_le_thetaSpan G la S hΘM hw hth0 hal
  have hTM := thetaSpan_le_integralForms G la S hΘM
  have hZlen := len_Zm_le G la hM.fg hDT hwM hth0M hal hzc hdet
  have hqne := quot_len_ne_top la (addL wF wL T) CRm T c G.th hM hsp
  have hLP' : Module.length (Op X la G.N) (↥(Q.AAp T (Q.mm S T e)) ⧸ (Q.AA T).comap (Q.AAp T (Q.mm S T e)).subtype) ≤
      ((Nat.choose (T - 1) (WeightFamilies.dimY D j) * ∑ ζ, (max 0 ⌈(ep (unifO X la G.N) ζ : ℝ) *
        ((T : ℝ) * Q.nu S ζ - (e : ℝ))⌉).toNat * fdeg ζ : ℕ) : ℕ∞) := by
    rw [finsum_eq_sum_of_fintype] at hLP
    exact hLP
  have hthΘ : ∀ i, toW X la (addL wF wL T) (G.th i) ∈ T0.ThW X S (addL wF wL T) wL wF T la := fun i => by
    show X.bc la (X.inc (addL wF wL T) (G.th i)) ∈ X.loc la (X.Theta S (addL wF wL T) wL wF T)
    exact Submodule.subset_span ⟨X.inc (addL wF wL T) (G.th i),
      (show X.emb _ (X.Thc S.sK (addL wF wL T)) ≤ X.Theta S (addL wF wL T) wL wF T from le_sup_right)
        ⟨_, hthK i, rfl⟩, rfl⟩
  have key := levelsQDesc (PtsG G la) (ep (unifO X la G.N)) fdeg (Q.nu S) v νs cp T
    (Nat.choose (T - 1) (WeightFamilies.dimY D j)) Q.Ila.toNat (fun ζ => one_le_ep_of_curve Q hC ζ) hT1 hcp hv hν
    (X.Ol la) (Op X la G.N) (X.Kl la) (Kp X la G.N) ↥(T0.WL X (addL wF wL T) la) ↥(Vw X la G.N (addL wF wL T))
    (WK X la G.w wF (a0 D j T)) (jW X la G.N (addL wF wL T)) (jW_isBaseChange X la G.N _ hM.span_eq_top)
    (unif X la) (unif_irreducible X la) (unifO_irreducible X la G.N)
    (T0.MW X (addL wF wL T) la) (T0.ThW X S (addL wF wL T) wL wF T la) (MggW X la (addL wF wL T) CRm T c)
    (N1 G la) (Zl G la) (Zm G la) (Np G la e) e G.rq
    (WeightFamilies.lenAt B la (WeightFamilies.Qm B CRm T c j (addL wF wL T) ⧸ Submodule.span (𝓞 B.KO)
      (Set.range fun i : Fin G.rq => (Submodule.Quotient.mk (G.th i) : WeightFamilies.Qm B CRm T c j (addL wF wL T))))).toNat
    (fun i => toW X la (addL wF wL T) (G.th i)) (Q.AA T) (Q.AAp T (Q.mm S T e)) (firstLength_le_prime_bound G la T) (rhoN G la e)
    hLat.1 hLat.2 (sup_le hN1 hZ1) (fun i => toW_mem_MW X la _ (G.th i))
    hthΘ
    (Submodule.comap_mono (Submodule.span_mono (Set.image_mono (T0.emb_mono X _ inf_le_left))))
    (fun x hx => jW_MggW_mem G la S CRm c hΘM hw hth' hth0 hal hCM x hx)
    ((quot_len_le X la (addL wF wL T) CRm T c G.th).trans (le_of_eq (ENat.natCast_toNat hqne).symm))
    (le_sup_of_le_left le_sup_left) (generators_le_poleSpan G la e) (Zl_le_Zm G la (hZ1.trans hTM)) (Zm_le_Np G la e)
    (rhoN_mem G Q S e hC hTie hw hth'M hDT hal) (ker_rhoN G la e (in64 G la hB) (hN1.trans hTM) hDT hal)
    (map_reduction_generators_eq G la e) (reduced_generators_le Q S hC hTie hw hth'M) (AA_le_AAp Q _)
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hZlen) (Or.inl ⟨he, fun ζ => ep_nu_int Q hTie ζ⟩) hLP' hLB U
  have hZn : ((Module.length (Op X la G.N) (↥(Zm G la) ⧸ (Zl G la).comap (Zm G la).subtype)).toNat : ℝ) ≤
      (Formalism.MainNotions.Gaps.SizeBoundsAlt.gaussC (B.Mlat j (addL wF wL T)) G.zc la : ℝ) := by
    exact_mod_cast ENat.toNat_le_of_le_natCast hZlen
  linarith
end Formalism.MainNotions.Gaps.EtaleWeightGaps
