-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.mem_vanI_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:39:01.773735+00:00
-- url     : https://prove2.me/submissions/7809b8ab-a132-48fa-83f3-7e47227ea326

import Mathlib
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_ce.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemCrit
import Definitions.hex_59.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ConstantCoeffQZeroEqP
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key
import Theorems.hex_37.hex_a0.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_MC_Nl_le_N
import Theorems.hex_0c.hex_28.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_MC_dvd_of_dg
import Theorems.hex_f7.hex_4a.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_MC_exists_inf_filV_eq_bot
import Theorems.hex_ba.hex_0e.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_MC_exists_le_filV
import Theorems.hex_ef.hex_a4.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_MC_filVB_anti
import Theorems.hex_bf.hex_fb.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_MC_indep_of_span
import Theorems.hex_12.hex_0d.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_MC_letE_mul_self
import Theorems.hex_ee.hex_60.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_MC_levN_sum
import Theorems.hex_10.hex_08.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_MC_mem_Nl_of
import Theorems.hex_c0.hex_ca.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_MC_rank_le
import Theorems.hex_13.hex_5e.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_MC_smulS_sub_cc
import Theorems.hex_ae.hex_d9.Thm_Formalism_MainNotions_UnusedSlot80_LevR_filLev_zero
import Theorems.hex_df.hex_2d.Thm_Formalism_MainNotions_UnusedSlot80_LevR_levN_letE
import Theorems.hex_78.hex_7d.Thm_Formalism_MainNotions_WachCoordinates_Br_letE_mul_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Module Formalism.MainNotions.N.Pv.LocalLengthBound.Ser Formalism.MainNotions.N.Pv.LocalLengthBound.MC
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution (hFr : IsFractionRing O LL) (T : LocLat G Qp LL O) (c : ZMod n) (ζ : LL)
    (hfree : Formalism.MainNotions.DeltaInvariantLattices.FreeLetter W T (W.Nl T c) c) (h3 : Formalism.MainNotions.DeltaInvariantLattices.p3 W T)
    (h4 : Formalism.MainNotions.UnusedSlot80.LevR.Lv1 W T c 0 ζ ∧ Formalism.MainNotions.UnusedSlot80.LevR.Lv2 W T c 0 ζ)
    [FiniteDimensional LL ↥(Formalism.MainNotions.DeltaInvariantLattices.ιDi W T c)]
    (y : W.DD T) (hy : y ∈ W.N T) (hyc : (letE c : LetA O n) • y = y) (k : ℕ)
    (hexp : ∀ j : ℤ, W.levN T c ζ ⟨y, hy⟩ j ∈ Formalism.MainNotions.WachCoordinates.FilLev W T c 0 ((k : ℤ) - j)) :
    y ∈ Formalism.MainNotions.DeltaInvariantLattices.vanI W c ζ k • W.N T := by
  obtain ⟨r, b, hbS, hu⟩ := hfree
  have hbN : ∀ m, b m ∈ W.N T := fun m => Nl_le_N W T c (hbS m)
  have hFa : Antitone (FilV PD (LL := LL) (V := T.V)) := filVB_anti PD
  have hfl : ∀ a, Formalism.MainNotions.WachCoordinates.FilLev W T c 0 a =
      Formalism.MainNotions.DeltaInvariantLattices.ιDi W T c ⊓ FilV PD (LL := LL) (V := T.V) a :=
    fun a => Formalism.MainNotions.UnusedSlot80.LevR.filLev_zero W T c a
  obtain ⟨a₀, h₀⟩ := exists_le_filV PD (Formalism.MainNotions.DeltaInvariantLattices.ιDi W T c)
  obtain ⟨a₁, h₁⟩ := exists_inf_filV_eq_bot PD (Formalism.MainNotions.DeltaInvariantLattices.ιDi W T c)
  let e : Fin r → ℤ → T.V ⊗[Qp] BdR := fun m => W.levN T c ζ ⟨b m, hbN m⟩
  have he : ∀ m k, e m k ∈ Formalism.MainNotions.DeltaInvariantLattices.ιDi W T c ⊓ FilV PD (LL := LL) (V := T.V) (-k) :=
    fun m k => hfl (-k) ▸ h4.1 _ k
  have hLB : ∀ m, LB (1 - a₁) (e m) := by
    intro m i hi
    have h := he m i
    have h' : e m i ∈ Formalism.MainNotions.DeltaInvariantLattices.ιDi W T c ⊓ FilV PD (LL := LL) (V := T.V) a₁ :=
      ⟨(Submodule.mem_inf.1 h).1, hFa (by omega) (Submodule.mem_inf.1 h).2⟩
    rw [h₁] at h'
    exact (Submodule.mem_bot LL).1 h'
  have hF : ∀ m k, e m k ∈ FilV PD (LL := LL) (V := T.V) (-k) :=
    fun m k => (Submodule.mem_inf.1 (he m k)).2

  have hexpand : ∀ (x : W.DD T) (hx : x ∈ W.N T), (letE c : LetA O n) • x = x →
      ∃ β : Fin r → PowerSeries O, x = ∑ m, (Pi.single c (β m) : LetA O n) • b m ∧
        ∀ j, W.levN T c ζ ⟨x, hx⟩ j =
          ∑ m, smulS (W.lev c ζ (Pi.single c (β m))) (e m) j := by
    intro x hx hxc
    obtain ⟨β, hβ, -⟩ := hu x (mem_Nl_of W hx hxc)
    refine ⟨β, hβ, fun j => ?_⟩
    have hs : ∑ m, (Pi.single c (β m) : LetA O n) • b m ∈ W.N T := hβ ▸ hx
    have e1 : (⟨x, hx⟩ : ↥(W.N T)) = ⟨_, hs⟩ := Subtype.ext hβ
    rw [e1]
    exact levN_sum W c ζ hbN _ hs j
  have hS : ∀ k : ℤ, ∀ w ∈ Formalism.MainNotions.DeltaInvariantLattices.ιDi W T c ⊓ FilV PD (LL := LL) (V := T.V) (-k),
      ∃ γ : Fin r → LL, (∀ j < k, ∑ m, γ m • e m j ∈ FilV PD (LL := LL) (V := T.V) (-j + 1)) ∧
        ∑ m, γ m • e m k - w ∈ FilV PD (LL := LL) (V := T.V) (-k + 1) := by
    intro k w hw
    rw [← hfl] at hw
    obtain ⟨x, α, hα, hlow, hk⟩ := h4.2 k w hw
    have hx'N : (letE c : LetA O n) • (x : W.DD T) ∈ W.N T := (W.N T).smul_mem _ x.2
    have hx'c : (letE c : LetA O n) • ((letE c : LetA O n) • (x : W.DD T)) =
        (letE c : LetA O n) • (x : W.DD T) := by rw [smul_smul, letE_mul_self]
    obtain ⟨β, -, hβ⟩ := hexpand _ hx'N hx'c
    have hxe : ∀ j, W.levN T c ζ x j =
        ∑ m, smulS (W.lev c ζ (Pi.single c (β m))) (e m) j := by
      intro j
      rw [← hβ j, ← Formalism.MainNotions.UnusedSlot80.LevR.levN_letE W T c ζ x j]
      rfl
    let γ : Fin r → LL := fun m => α * PowerSeries.constantCoeff (W.lev c ζ (Pi.single c (β m)))
    have key : ∀ j, α • W.levN T c ζ x j - ∑ m, γ m • e m j ∈
        FilV PD (LL := LL) (V := T.V) (-j + 1) := by
      intro j
      have e2 : α • W.levN T c ζ x j - ∑ m, γ m • e m j =
          ∑ m, α • (smulS (W.lev c ζ (Pi.single c (β m))) (e m) j -
            PowerSeries.constantCoeff (W.lev c ζ (Pi.single c (β m))) • e m j) := by
        rw [hxe j, Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [smul_sub, mul_smul]
      rw [e2]
      exact Submodule.sum_mem _ fun m _ =>
        Submodule.smul_mem _ _ (smulS_sub_cc hFa (hLB m) (hF m) _ j)
    refine ⟨γ, fun j hj => ?_, ?_⟩
    · have h1 : α • W.levN T c ζ x j ∈ FilV PD (LL := LL) (V := T.V) (-j + 1) := by
        have := hlow j hj
        rw [hfl] at this
        exact (Submodule.mem_inf.1 this).2
      have := Submodule.sub_mem _ h1 (key j)
      rwa [sub_sub_cancel] at this
    · have h1 : α • W.levN T c ζ x k - w ∈ FilV PD (LL := LL) (V := T.V) (-k + 1) := by
        rw [hfl] at hk
        exact (Submodule.mem_inf.1 hk).2
      have := Submodule.sub_mem _ h1 (key k)
      rwa [sub_sub_sub_cancel_left] at this
  have hr := rank_le W hFr T c hbS hu h3
  have hind := indep_of_span hFa (Formalism.MainNotions.DeltaInvariantLattices.ιDi W T c) a₀ a₁ h₀ h₁ he hS hr
  obtain ⟨β, hβ, hyβ⟩ := hexpand y hy hyc
  have hdg : ∀ j : ℤ, ∑ m, smulS (W.lev c ζ (Pi.single c (β m))) (e m) j ∈
      FilV PD (LL := LL) (V := T.V) ((k : ℤ) - j) := by
    intro j
    have := hexp j
    rw [hyβ j, hfl] at this
    exact (Submodule.mem_inf.1 this).2
  have hdvd := dvd_of_dg hFa (Formalism.MainNotions.DeltaInvariantLattices.ιDi W T c) a₁ h₁ he hind k _ hdg
  rw [hβ]
  refine Submodule.sum_mem _ fun m _ => Submodule.smul_mem_smul ?_ (hbN m)
  show W.lev c ζ (Pi.single c (β m)) ∈ Ideal.span {(PowerSeries.X : PowerSeries LL) ^ k}
  exact Ideal.mem_span_singleton.2 (hdvd m)
end Formalism.MainNotions.N.Pv.LocalLengthBound
