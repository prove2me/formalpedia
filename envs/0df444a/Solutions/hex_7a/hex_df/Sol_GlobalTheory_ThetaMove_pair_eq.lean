-- Prove2me | solution 1 for GlobalTheory.ThetaMove.pair_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:39:09.538204+00:00
-- url     : https://prove2.me/submissions/729e8a53-7989-4878-96da-ba1404138926

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_7a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralDensEqZero
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_75.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerOComponents
import Definitions.hex_dc.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SmulMemLocPPerO
import Definitions.hex_32.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsSdLatTwOExpS
import Definitions.hex_e6.hex_74.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsNatMulIntegral
import Definitions.hex_96.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexEqProdLocP
import Definitions.hex_f4.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CrdSurjective
import Definitions.hex_93.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexLocPNeZero
import Definitions.hex_e0.hex_34.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsTransvSurjInv
import Definitions.hex_a6.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiIndEqInter
import Definitions.hex_f4.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SignedLiftWEq
import Definitions.hex_05.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatSumReindexOfLeSup
import Definitions.hex_a3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JetOpIdentityOfEntire
import Definitions.hex_0d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormEqOfSplit
import Definitions.hex_28.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitOfConjPNe
import Definitions.hex_bb.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdDifferent
import Definitions.hex_8c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnderEqIffMapLe
import Definitions.hex_6a.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLocalIdele
import Definitions.hex_f8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelNotMemRowSG
import Definitions.hex_bf.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DeltaNeZero
import Definitions.hex_b8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemMulLatIff
import Theorems.hex_45.hex_91.Thm_GlobalTheory_ThetaMove_Dom_inf_le
import Theorems.hex_62.hex_80.Thm_GlobalTheory_ThetaMove_Dom_le_sup
import Theorems.hex_ba.hex_44.Thm_GlobalTheory_ThetaMove_Dom_refl
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_7c.hex_74.Thm_GlobalTheory_ThetaMove_Full_approx
import Theorems.hex_ec.hex_a9.Thm_GlobalTheory_ThetaMove_Full_inf
import Theorems.hex_c5.hex_2d.Thm_GlobalTheory_ThetaMove_PeriodTwist_twO_perO
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_ThetaMove_Step_cosSum_inter
import Theorems.hex_ab.hex_a6.Thm_GlobalTheory_ThetaMove_TwistSd_isSdLat_twO_expS
import Theorems.hex_88.hex_7d.Thm_GlobalTheory_ThetaMove_dom_per
import Theorems.hex_95.hex_cb.Thm_GlobalTheory_ThetaMove_dom_tw
import Theorems.hex_7e.hex_fe.Thm_GlobalTheory_ThetaMove_embH_injective
import Theorems.hex_28.hex_ee.Thm_GlobalTheory_ThetaMove_expS_bound
import Theorems.hex_e2.hex_7c.Thm_GlobalTheory_ThetaMove_full_per
import Theorems.hex_9e.hex_cb.Thm_GlobalTheory_ThetaMove_idx_formula
import Theorems.hex_a0.hex_23.Thm_GlobalTheory_ThetaMove_idx_ne
import Theorems.hex_d4.hex_c7.Thm_GlobalTheory_ThetaMove_isHerm_HV
import Theorems.hex_c4.hex_31.Thm_GlobalTheory_ThetaMove_latSum_const_mul
import Theorems.hex_bb.hex_98.Thm_GlobalTheory_ThetaMove_localization_inf
import Theorems.hex_64.hex_48.Thm_GlobalTheory_ThetaMove_mem_divLat_iff
import Theorems.hex_44.hex_7f.Thm_GlobalTheory_ThetaMove_mem_homAt_iff
import Theorems.hex_7c.hex_3c.Thm_GlobalTheory_ThetaMove_mem_localization_of_mem
import Theorems.hex_df.hex_11.Thm_GlobalTheory_ThetaMove_mem_localization_twist
import Theorems.hex_10.hex_ae.Thm_GlobalTheory_ThetaMove_mem_of_locP
import Theorems.hex_02.hex_60.Thm_GlobalTheory_ThetaMove_norm_pos
import Theorems.hex_fe.hex_a9.Thm_GlobalTheory_ThetaMove_thInd_eq
import Theorems.hex_2b.hex_4b.Thm_GlobalTheory_ThetaMove_tw_dom
import Theorems.hex_1b.hex_49.Thm_GlobalTheory_latSum_reindex_of_le_sup
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField IsDedekindDomain
noncomputable section
namespace GlobalTheory.ThetaMove
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree
section Lattices
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Finset (HeightOneSpectrum (𝓞 E))}
variable {a b : ℕ} {AA : Submodule (𝓞 E) E}
theorem mem_mulLat_iff {N : Submodule (𝓞 E) (Sp E a)} {N' : Submodule (𝓞 E) (Sp E b)}
    (hU : ∀ P ∈ S, localization₂ P.asIdeal AA = localization₂ P.asIdeal (1 : Submodule (𝓞 E) E)) (h : IsSdLat N) {c : ℕ} (hc : 0 < c) (x : HomE E a b) :
    x ∈ mulLat c (homAt S N N') ↔ ∀ P ∈ S, x ∈ localization₂ P.asIdeal (perO AA N (twist₂ N' c (expS S))) := by
  have hcE : (c : E) ≠ 0 := by exact_mod_cast hc.ne'
  have e : ∀ y : HomE E a b, (c : 𝓞 E) • y = (c : E) • y := fun y => by rw [← algebraMap_smul E, map_natCast]
  have h1 : x ∈ mulLat c (homAt S N N') ↔ (c : E)⁻¹ • x ∈ homAt S N N' := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [e, smul_smul, hcE] using hy
    · intro hx
      exact ⟨_, hx, by simp [e, smul_smul, hcE]⟩
  rw [h1, mem_homAt_iff hU h, ← GlobalTheory.ThetaMove.PeriodTwist.twO_perO E a b AA N N' c _ h.1.fg hc (expS_bound S)]
  refine forall₂_congr fun P hP => ?_
  rw [mem_localization_twist _ hc (expS_bound S), expS, if_pos hP, zpow_one]
end Lattices
end GlobalTheory.ThetaMove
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
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.ThetaMove
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree
variable {X : Fields} {A : Amb X} {a b : ℕ} {S : Finset (HeightOneSpectrum (𝓞 X.E))}
theorem solution (hA : Moves A a b) (hS : ∀ P ∈ S, conjPrime₂ P ∉ S) (hU : A.AAUnit S)
    {N F G : Submodule (𝓞 X.E) (Sp X.E a)} {N' F' G' : Submodule (𝓞 X.E) (Sp X.E b)} (h : IsSdLat N) (h' : IsSdLat N')
    (f : IsSdLat F) (f' : IsSdLat F') (g : IsSdLat G) (g' : IsSdLat G') {cA c : ℕ} (hcA : 0 < cA) (hc : 0 < c)
    (dG : Dom S N G) (dF : Dom S F N) (dG' : Dom S G' (twist₂ N' cA fun Q => -expS S Q)) (dF' : Dom S (twist₂ N' c (expS S)) F')
    {Ξ : HomE X.E a b → ℂ} (hΞ : InBox S cA c N N' Ξ) (z : VCx X.Tau a b) :
    latSum (divLat cA (homAt S N N')) (mulLat c (homAt S N N')) (fun x => Ξ x * ((A.chiF a b N N')⁻¹ * A.thInd S N N' c x z)) =
      ((Real.sqrt (∏ P ∈ S, ((Ideal.absNorm P.asIdeal : ℕ) : ℝ) ^ (volExp P N N' - volExp P F F')) : ℝ) : ℂ)⁻¹ *
        cosSum (Formalism.L2.Ker.HV A.sc) (alV A.d A.sc) (embH (X.embC A.σ₀) A.δ) (perO A.AA G G') (perO A.AA F F') (vac A F F') Ξ z := by
  obtain ⟨hδ, hτ, hfg, hne, hv, hm, hm'⟩ := id hA
  obtain ⟨tw, -⟩ := GlobalTheory.ThetaMove.TwistSd.isSdLat_twO_expS X.E b N' c S hS h' hc
  obtain ⟨-, tw'⟩ := GlobalTheory.ThetaMove.TwistSd.isSdLat_twO_expS X.E b N' cA S hS h' hcA
  have inj := embH_injective (a := a) (b := b) (X.embC A.σ₀) hδ
  have d0 : Dom S (perO A.AA G G') (perO A.AA N (twist₂ N' cA fun Q => -expS S Q)) := dom_per g h dG dG'
  have d1 : Dom S (perO A.AA N (twist₂ N' cA fun Q => -expS S Q)) (perO A.AA N N') := dom_per h h (Dom.refl _ _) (tw_dom _ hcA)
  have d2 : Dom S (perO A.AA N N') (perO A.AA N (twist₂ N' c (expS S))) := dom_per h h (Dom.refl _ _) (dom_tw _ hc)
  have d3 : Dom S (perO A.AA N (twist₂ N' c (expS S))) (perO A.AA N F') := dom_per h h (Dom.refl _ _) dF'
  have d4 : Dom S (perO A.AA N F') (perO A.AA F F') := dom_per h f dF (Dom.refl _ _)
  have dB := (d0.trans d1).trans d2
  have mC := fun x => mem_mulLat_iff (N' := N') hU h hc x
  have mD := fun x => mem_divLat_iff (N' := N') hU h hcA x
  have r1 := GlobalTheory.latSum_reindex_of_le_sup X.E _ (divLat cA (homAt S N N')) (mulLat c (homAt S N N')) (perO A.AA G G') (perO A.AA N (twist₂ N' c (expS S)))
    (fun x => Ξ x * ((A.chiF a b N N')⁻¹ * A.thInd S N N' c x z))
    (fun t => ((Real.sqrt ((perO A.AA N (twist₂ N' c (expS S))).toAddSubgroup.relIndex (perO A.AA N N').toAddSubgroup : ℕ) : ℝ) : ℂ)⁻¹ *
      (Ξ t * (alV A.d A.sc (embH (X.embC A.σ₀) A.δ t) *
          opU (Formalism.L2.Ker.HV A.sc) (-(embH (X.embC A.σ₀) A.δ t)) (vac A N (twist₂ N' c (expS S))) z)))
    (fun x hx => (mD x).2 fun P hP => (d1.trans d2).1 P hP ((mC x).1 hx P hP))
    (fun t ht => ⟨fun hb => (mC t).2 fun P _ => mem_localization_of_mem P hb, fun hb => mem_of_locP fun Q => by
      by_cases hQ : Q ∈ S
      · exact (mC t).1 hb Q hQ
      · exact dB.2 Q hQ (mem_localization_of_mem Q ht)⟩)
    (fun x hx => by
      obtain ⟨t, h1, h2⟩ := ((full_per g g' hne).inf (full_per h tw hne)).approx S x
      simp only [localization_inf, Submodule.mem_inf] at h1 h2
      refine Submodule.mem_sup.2 ⟨t, mem_of_locP fun Q => ?_, -(t - x), neg_mem ((mC _).2 fun P hP => (h1 P hP).2), by abel⟩
      by_cases hQ : Q ∈ S
      · simpa using add_mem (h1 Q hQ).1 (d0.1 Q hQ ((mD x).1 hx Q hQ))
      · exact (h2 Q hQ).1)
    (fun x _ t ht htx => by
      have := hΞ.2 x _ htx
      rw [add_sub_cancel] at this
      simp only [thInd_eq hA hS hU h h' g g' hc dB ht htx z, this]
      ring)
    (fun t _ ht => by
      have : Ξ t = 0 := by_contra fun h0 => ht (hΞ.1 t h0)
      simp [this])
  have s1 := GlobalTheory.ThetaMove.Step.cosSum_inter X.E _ _ (Formalism.L2.Ker.HV A.sc) (alV A.d A.sc) (embH (X.embC A.σ₀) A.δ) (perO A.AA G G')
    (perO A.AA N (twist₂ N' c (expS S))) (perO A.AA N F') (vac A N F') Ξ (isHerm_HV _) inj (hv _ _ g g').2.2.1 (hv _ _ g g').2.2.2
    (hv _ _ h tw).2.2.1 (hv _ _ h tw).2.2.2 (hv _ _ h f').2.1.2 (dB.inf_le d3)
    (dB.le_sup d3 (full_per g g' hne) (full_per h tw hne) (full_per h f' hne)) (idx_ne hU hne g h g' f' (dB.trans d3))
    (fun t _ y hy => hΞ.2 t y ((mC y).2 fun P _ => mem_localization_of_mem P hy.1)) z
  have s2 := GlobalTheory.ThetaMove.Step.cosSum_inter X.E _ _ (Formalism.L2.Ker.HV A.sc) (alV A.d A.sc) (embH (X.embC A.σ₀) A.δ) (perO A.AA G G')
    (perO A.AA N F') (perO A.AA F F') (vac A F F') Ξ (isHerm_HV _) inj (hv _ _ g g').2.2.1 (hv _ _ g g').2.2.2
    (hv _ _ h f').2.2.1 (hv _ _ h f').2.2.2 (hv _ _ f f').2.1.2 ((dB.trans d3).inf_le d4)
    ((dB.trans d3).le_sup d4 (full_per g g' hne) (full_per h f' hne) (full_per f f' hne))
    (idx_ne hU hne g f g' f' ((dB.trans d3).trans d4))
    (fun t _ y hy => hΞ.2 t y ((mC y).2 fun P hP => d3.1 P hP (mem_localization_of_mem P hy.1))) z
  have m1 := hm N F' _ h f' tw
  have m2 := hm' F N F' f h f'
  have s1' : cosSum (Formalism.L2.Ker.HV A.sc) (alV A.d A.sc) (embH (X.embC A.σ₀) A.δ) (perO A.AA G G') (perO A.AA N (twist₂ N' c (expS S)))
      (vac A N (twist₂ N' c (expS S))) Ξ z = _ := m1 ▸ s1
  have s2' : cosSum (Formalism.L2.Ker.HV A.sc) (alV A.d A.sc) (embH (X.embC A.σ₀) A.δ) (perO A.AA G G') (perO A.AA N F')
      (vac A N F') Ξ z = _ := m2 ▸ s2
  rw [r1, latSum_const_mul]
  change _ * cosSum (Formalism.L2.Ker.HV A.sc) (alV A.d A.sc) (embH (X.embC A.σ₀) A.δ) (perO A.AA G G') (perO A.AA N (twist₂ N' c (expS S)))
      (vac A N (twist₂ N' c (expS S))) Ξ z = _
  rw [s1', s2', ← mul_assoc, ← mul_assoc, ← mul_inv, ← mul_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (by positivity), idx_formula hU hne h h h' tw d2,
    idx_formula hU hne h h tw f' d3, idx_formula hU hne h f f' f' d4, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 4
  refine Finset.prod_congr rfl fun P _ => ?_
  rw [← zpow_add₀ (norm_pos P).ne', ← zpow_add₀ (norm_pos P).ne']
  congr 1
  ring
