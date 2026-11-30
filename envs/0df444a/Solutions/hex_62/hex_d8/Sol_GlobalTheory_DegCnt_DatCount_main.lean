-- Prove2me | solution 1 for GlobalTheory.DegCnt.DatCount.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:19:52.177048+00:00
-- url     : https://prove2.me/submissions/c47f08a8-3279-410c-bee5-210807042980

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_81.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDiscriminantOrderNeZeroUnimodula
import Definitions.hex_09.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeQuotientGensAndIntermediateCount
import Definitions.hex_87.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardEmbeddedDataWithGivenFixedLattice
import Theorems.hex_80.hex_de.Thm_GlobalTheory_DegCnt_DatCount_exists_fun_span
import Theorems.hex_d1.hex_ac.Thm_GlobalTheory_DegCnt_DatCount_GenBy_trans
import Theorems.hex_e3.hex_fe.Thm_GlobalTheory_DegCnt_DatCount_genBy_dual
import Theorems.hex_2c.hex_f2.Thm_GlobalTheory_DegCnt_DatCount_flip_nondeg
import Theorems.hex_2c.hex_ae.Thm_GlobalTheory_DegCnt_DatCount_fixLat_le
import Theorems.hex_cc.hex_4f.Thm_GlobalTheory_DegCnt_DatCount_fixLat_isLattice
import Theorems.hex_ea.hex_9f.Thm_GlobalTheory_DegCnt_DatCount_div_mem_dual
import Theorems.hex_c7.hex_8a.Thm_GlobalTheory_DegCnt_DatCount_graph_le
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ac.hex_47.Thm_Formalism_HermitianLatticesTheory_dualBasic
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_75.hex_10.Thm_GlobalTheory_Mass_DiscOrder_idxN_dual
import Theorems.hex_23.hex_e4.Thm_GlobalTheory_Mass_DiscOrder_idxN_mul
import Theorems.hex_c0.hex_01.Thm_GlobalTheory_Mass_DiscOrder_idxN_ne_zero
import Theorems.hex_dc.hex_61.Thm_GlobalTheory_Mass_DiscOrder_main
import Theorems.hex_42.hex_6a.Thm_GlobalTheory_Mass_LatticeGens_card_map_mkQ
import Theorems.hex_78.hex_f5.Thm_GlobalTheory_Mass_LatticeGens_gens_and_count
import Theorems.hex_ff.hex_cc.Thm_GlobalTheory_Mass_LatticeGens_idxN_smul_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.DatCount
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.DegCnt.DatCount
theorem _root_.solution : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (H : HermSpace K V), Formalism.HermitianLatticesTheory.IsCMUnram K → GlobalTheory.Mass.PD H.B.flip → ∀ (L₀ : Submodule (𝓞 K) V) (g j D₀ : ℕ), GlobalTheory.Mass.IsIntLat H.B.flip L₀ → GlobalTheory.Mass.discN H.B.flip L₀ = D₀ → GenBy (Formalism.HermitianLatticesTheory.dual H.B.flip L₀) L₀ 1 → 2 ≤ g → ∀ (La : Submodule (𝓞 K) V) (x : ℕ), ((({d | IsDat H g L₀ j x d ∧ fixLat d.2 = La}).encard : ℕ∞) : ℝ≥0∞) ≤ ((x : ℝ≥0∞) * D₀) ^ (3 * (2 * j + 1)) := by
  intro K V _ _ _ _ _ _ _ _ H hK _ L₀ g j D₀ hL₀ hD hcyc hg La x
  set S := {d | IsDat H g L₀ j x d ∧ fixLat d.2 = La} with hSdef
  rcases S.eq_empty_or_nonempty with hS | ⟨d₀, hd₀, hd₀'⟩
  · rw [hS]; simp
  have hs := flip_isSymm H
  have hn := flip_nondeg H
  have hg0 : (g : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hgK : algebraMap (𝓞 K) K g ≠ 0 := by simpa using (by omega : g ≠ 0)
  obtain ⟨an, -, -, hint, -⟩ := Formalism.HermitianLatticesTheory.dualBasic (𝓞 K) K V H.B.flip hs Formalism.HermitianLatticesTheory.star_algebraMap_ringOfIntegers_mem_range
  have hLa : Submodule.IsLattice K La := hd₀' ▸ fixLat_isLattice hg0 hd₀.1.1 hL₀.1 hd₀.2.2.1
  have hle : La ≤ L₀ := hd₀' ▸ (fixLat_le hd₀.2.2.1).2
  have hx : GlobalTheory.Mass.idxN L₀ La = x := hd₀' ▸ hd₀.2.2.2.1
  have hgen : GenBy L₀ La j := hd₀' ▸ hd₀.2.2.2.2
  have hx0 : x ≠ 0 := hx ▸ GlobalTheory.Mass.DiscOrder.idxN_ne_zero hLa hL₀.1.fg
  have hD0 : D₀ ≠ 0 := hD ▸ (GlobalTheory.Mass.DiscOrder.main K V H.B.flip hK hs hn L₀ hL₀).1
  have h0d := (hint L₀).1 hL₀.2
  have hdd := an _ _ hle
  set Ld := Formalism.HermitianLatticesTheory.dual H.B.flip La with hLd
  have i1 : GlobalTheory.Mass.idxN Ld L₀ = D₀ * x := by
    rw [← GlobalTheory.Mass.DiscOrder.idxN_mul h0d hdd, GlobalTheory.Mass.DiscOrder.idxN_dual _ hs hn hLa x L₀ hL₀.1 hle hx, ← hD]
    rfl
  have i2 : GlobalTheory.Mass.idxN Ld La = x * (D₀ * x) := by
    rw [← GlobalTheory.Mass.DiscOrder.idxN_mul hle (h0d.trans hdd), hx, i1]
  have g1 : GenBy Ld (Formalism.HermitianLatticesTheory.dual H.B.flip L₀) j :=
    genBy_dual _ hgen hx0 fun y hy => hx ▸ GlobalTheory.Mass.LatticeGens.idxN_smul_mem La L₀ hy
  obtain ⟨t, htc, ht⟩ := GenBy.trans (GenBy.trans g1 hcyc) hgen
  obtain ⟨c1, c2⟩ := (GlobalTheory.Mass.LatticeGens.gens_and_count K V La Ld (hle.trans (h0d.trans hdd))
    (by rw [i2]; positivity)).2 (2 * j + 1) t (by omega) ht
  have c3 : ∀ L : Submodule (𝓞 K) V, La ≤ L ∧ L ≤ Ld → ∃ u : Fin (2 * j + 1) → V,
      L = La ⊔ Submodule.span (𝓞 K) (Set.range u) := by
    intro L hL
    obtain ⟨t', h1, h2⟩ := c2 L hL.1 hL.2
    obtain ⟨u, hu⟩ := exists_fun_span (R := 𝓞 K) t' h1
    exact ⟨u, by rw [hu]; exact h2⟩
  choose! gen hgen' using c3
  have c4 : ∀ d ∈ S, La ≤ d.1 ∧ d.1 ≤ Ld := by
    rintro d ⟨hd, hd'⟩
    have h1 : La ≤ d.1 := hd' ▸ (fixLat_le hd.2.2.1).1
    exact ⟨h1, ((hint _).1 hd.1.2).trans (an _ _ h1)⟩
  have c5 : ∀ d ∈ S, ∀ i, ∃ y, (gen d.1 i, y) ∈ d.2 := by
    intro d hd i
    refine hd.1.2.2.1.2.2.1 _ ?_
    rw [hgen' d.1 (c4 d hd)]
    rw [← hgen' d.1 (c4 d hd)]
    exact (hgen' d.1 (c4 d hd)).ge (Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩))
  choose! ι hι using c5
  let Q : Set (V ⧸ L₀) := Ld.map L₀.mkQ
  have hQ : Q.encard = ((D₀ * x : ℕ) : ℕ∞) := by
    have h1 : Nat.card Q = D₀ * x := (GlobalTheory.Mass.LatticeGens.card_map_mkQ L₀ Ld).trans i1
    have : Finite Q := Nat.finite_of_card_ne_zero (by rw [h1]; positivity)
    rw [← h1, Nat.card_coe_set_eq, (Set.toFinite Q).cast_ncard_eq]
  let F : Submodule (𝓞 K) V × Submodule (𝓞 K) (V × V) → Submodule (𝓞 K) V × (Fin (2 * j + 1) → V ⧸ L₀) :=
    fun d => (d.1, fun i => L₀.mkQ ((algebraMap (𝓞 K) K g)⁻¹ • (gen d.1 i - ι d i)))
  have hmaps : Set.MapsTo F S ({L | La ≤ L ∧ L ≤ Ld} ×ˢ Set.univ.pi fun _ => Q) := by
    intro d hd
    refine ⟨c4 d hd, fun i _ => Submodule.mem_map_of_mem ?_⟩
    have := div_mem_dual hg0 hd.1.2.2.1 (hι d hd i)
    rwa [hd.2] at this
  have hle' : ∀ d ∈ S, ∀ d' ∈ S, F d = F d' → d.2 ≤ d'.2 := by
    rintro ⟨L', Γ₁⟩ hd ⟨L'', Γ₂⟩ hd' e
    obtain rfl : L' = L'' := congrArg Prod.fst e
    have m1 : IsModIso H (g : 𝓞 K) L' L₀ Γ₁ := hd.1.2.2.1
    have m2 : IsModIso H (g : 𝓞 K) L' L₀ Γ₂ := hd'.1.2.2.1
    have f1 : fixLat Γ₁ = La := hd.2
    have f2 : fixLat Γ₂ = La := hd'.2
    refine graph_le m1 m2 (f1.trans f2.symm) (S := Set.range (gen L')) (by rw [f1]; exact hgen' L' (c4 _ hd)) ?_
    rintro _ ⟨i, rfl⟩
    refine ⟨ι (L', Γ₁) i, hι _ hd i, ?_⟩
    have e1 := (Submodule.Quotient.eq L₀).1 (congrFun (congrArg Prod.snd e) i)
    have e2 : ((0 : V), ι (L', Γ₂) i - ι (L', Γ₁) i) ∈ Γ₂ := by
      refine m2.2.1 ⟨Submodule.zero_mem _, _, e1, ?_⟩
      change (g : 𝓞 K) • (_ : V) = _
      rw [← algebraMap_smul K (g : 𝓞 K), ← smul_sub, LinearMap.id_apply, smul_smul, mul_inv_cancel₀ hgK, one_smul]
      simp
    simpa using Γ₂.sub_mem (hι _ hd' i) e2
  have hinj : Set.InjOn F S := fun d hd d' hd' e =>
    Prod.ext (congrArg Prod.fst e :) (le_antisymm (hle' d hd d' hd' e) (hle' d' hd' d hd e.symm))
  have hb := Set.encard_le_encard_of_injOn hmaps hinj
  rw [Set.encard_prod, Set.encard_pi_eq_prod_encard, hQ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hb
  rw [i2] at c1
  have hnat : (x * (D₀ * x)) ^ (2 * j + 1) * (D₀ * x) ^ (2 * j + 1) ≤ (x * D₀) ^ (3 * (2 * j + 1)) := by
    rw [pow_mul, ← mul_pow]
    refine Nat.pow_le_pow_left ?_ _
    calc x * (D₀ * x) * (D₀ * x) = x ^ 3 * D₀ ^ 2 * 1 := by ring
      _ ≤ x ^ 3 * D₀ ^ 2 * D₀ := Nat.mul_le_mul_left _ (Nat.pos_of_ne_zero hD0)
      _ = _ := by ring
  have hfin : S.encard ≤ (((x * D₀) ^ (3 * (2 * j + 1)) : ℕ) : ℕ∞) := by
    refine (hb.trans (mul_le_mul_left c1 _)).trans ?_
    exact_mod_cast hnat
  have := ENat.toENNReal_le.2 hfin
  simpa using this
end GlobalTheory.DegCnt.DatCount
