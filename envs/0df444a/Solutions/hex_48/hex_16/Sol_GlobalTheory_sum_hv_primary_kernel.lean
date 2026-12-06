-- Prove2me | solution 1 for GlobalTheory.sum_hv_primary_kernel
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:30:59.436391+00:00
-- url     : https://prove2.me/submissions/cc194829-4cf7-4597-b130-1d0182049869

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_8c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_InZhIffKillsAdapted
import Definitions.hex_57.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_EqOfSqEqOfOdd
import Definitions.hex_79.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUniqueSymmetricTranslateOddLevel
import Definitions.hex_6c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SumSupportCMul
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ReachedSectionRegularOnIntegralModelStatement
import Definitions.hex_87.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralChartFormalBiextensionGaugeBoundStatement
import Definitions.hex_9c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupPointsOfIntegralChartSpecStatement
import Definitions.hex_44.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SplitKernelFormalGroupOfRationalTorsionStatement
import Definitions.hex_5d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_KillsFormalPointsIffMemCoordinateKernelStatement
import Definitions.hex_17.hex_61.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SumHarmonicValuesFormalKernelSimilitudeStatement
import Definitions.hex_3d.hex_59.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ShortPlaceB
import Definitions.hex_48.hex_40.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SumHvPrimaryKernel
import Theorems.hex_54.hex_af.Thm_GlobalTheory_CoreTrace_Rel_symm
import Theorems.hex_5d.hex_b1.Thm_GlobalTheory_CoreTrace_Rel_trans
import Theorems.hex_a7.hex_b4.Thm_GlobalTheory_CoreTrace_adj_mul
import Theorems.hex_72.hex_e4.Thm_GlobalTheory_CoreTrace_exists_cpt
import Theorems.hex_4f.hex_ce.Thm_GlobalTheory_CoreTrace_pow_eq_one_of_coprime
import Theorems.hex_d9.hex_9e.Thm_GlobalTheory_CoreTrace_pow_eq_one_of_kills
import Theorems.hex_a2.hex_69.Thm_GlobalTheory_CoreTrace_rel_of_moves
import Theorems.hex_4d.hex_b3.Thm_GlobalTheory_CoreTrace_sum_cosets
import Theorems.hex_6c.hex_70.Thm_GlobalTheory_PlaceInt_hv_linear
import Theorems.hex_30.hex_fe.Thm_GlobalTheory_T_formal_group_points_of_integral_chart_spec
import Theorems.hex_15.hex_99.Thm_GlobalTheory_T_integralChart_formalBiextension_gauge_bound
import Theorems.hex_33.hex_d4.Thm_GlobalTheory_T_kills_formalPoints_iff_mem_coordinateKernel
import Theorems.hex_3b.hex_7b.Thm_GlobalTheory_T_reachedSection_regular_on_integralModel
import Theorems.hex_a3.hex_9e.Thm_GlobalTheory_T_splitKernel_formalGroup_of_rational_torsion
import Theorems.hex_5a.hex_91.Thm_GlobalTheory_T_sum_harmonicValues_formalKernel_similitude
import Theorems.hex_77.hex_73.Thm_GlobalTheory_existsUnique_moves
import Theorems.hex_11.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_le_nval_sum
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
set_option autoImplicit false
open GlobalTheory
open CoreTrace
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y), Good3 C → ∀ nab : NabV Xo c, IsNab Xo c nab → ∀ (e : ℕ) (ρ : ℝ) (w : (E →+* ℂ) × ℕ → ℕ) (n : ℕ), 0 < e → ChBound C e ρ w n → ∀ (ℓ : ℕ), ℓ.Prime → ¬ IsUnit (ℓ : T.V) → ∀ (N k M k₁ : ℕ) (p q g : Matrix (Fin n) (Fin n) (𝓞 E)), Odd N → IsSim H (p * q) (N ^ 2) → N ^ 2 = k * M → Nat.Coprime k ℓ → AllRat Xo (xOf y) M → Nat.Coprime k₁ ℓ → g * q = ((k₁ * N : ℕ) : 𝓞 E) • (1 : Matrix (Fin n) (Fin n) (𝓞 E)) → ∀ (J : Type) [Fintype J] (a : J → Fin n → (ptO Xo (xOf y) ⟶ Xo.univ.t.G)), Function.Injective a → (∀ u : Fin n → (ptO Xo (xOf y) ⟶ Xo.univ.t.G), (∃ i, a i = u) ↔ (Kills Xo (p * q) u ∧ ∀ b, (∃ j : ℕ, u b ^ (ℓ ^ j) = 1))) → (∀ i i' (ε : Fin n → Γ((ptO Xo (xOf y)).left, ⊤)ˣ), (∀ b, WeilIs Xo.univ.t.G Xo.univ.t.PP.L ((N ^ 2 : ℕ) : ℤ) (a i b) (a i' b) (ε b)) → ∏ b, ε b = 1) → ∀ (F : Fin n → SecN Xo (xOf y) (N ^ 2)) (G : J → Fin n → SecN Xo (xOf y) (N ^ 2)), (∀ b, Reach Xo (sOf1 y) (N ^ 2) (F b)) → (∀ b (u : (ptO Xo (xOf y) ⟶ Xo.univ.t.G)), (∃ j : ℕ, u ^ (ℓ ^ j) = 1) → u ^ N = 1 → Moves Xo u (F b) (F b)) → (∀ i b, Moves Xo (a i b) (F b) (G i b)) → ∀ (P : MvPolynomial (LtN Dw n) c.F) (s : c.F), P ∈ HH c w n → MvPolynomial.map io (MvPolynomial.C s * pushL c ((p * q).map (algebraMap (𝓞 E) E)) P) ∈ FFV (Dw := Dw) T w n → letI := io.toAlgebra; ∃ z : T.Fr, ((-ρ : ℝ) : EReal) ≤ nval T.V e z ∧ io s * ∑ i, hv Xo c nab y.1 (N ^ 2) (G i) P = (Nat.card {i : J // Kills Xo q (a i)} : T.Fr) * io (∏ τ : E →+* ℂ, embK c τ p.det ^ Dw.mult τ) * z := by
  intro E _ _ _ H Dw l Xo c _ hbar T io y C hC nab hnab e ρ w n he hB ℓ hℓ hℓu N k M k₁ p q g hN hsim hkM hk hM hk₁ hg
    J _ a hinj hrange hiso F G hF hfix hG P s hP hPs
  classical
  letI := io.toAlgebra
  have hodd : Odd (N ^ 2) := hN.pow
  obtain ⟨B, hBT, -⟩ := GlobalTheory.T.integralChart_formalBiextension_gauge_bound E H Dw l Xo c hbar T io y C
  obtain ⟨f1, -, fmul, -, -⟩ := GlobalTheory.T.formal_group_points_of_integral_chart_spec E H Dw l Xo c hbar T io y C B hBT
  have hadj := adj_mul hsim
  have hM0 : 0 < M := Nat.pos_of_ne_zero fun h0 => hodd.pos.ne' (by rw [hkM, h0, Nat.mul_zero])
  have hprim := (GlobalTheory.T.splitKernel_formalGroup_of_rational_torsion E H Dw l Xo c hbar T io y C hC B hBT ℓ hℓ hℓu n (p * q) _ k M hk hM0
    (by rw [hadj, hkM]) hM).2
  let W : Subgroup (Fin n → (ptO Xo (xOf y) ⟶ Xo.univ.t.G)) := kerSub Xo _ (p * q) ⊓ primSub Xo _ ℓ
  have hW : ∀ u, u ∈ W ↔ ∃ i, a i = u := fun u => (hrange u).symm
  let eq : J ≃ W := Equiv.ofBijective (fun i => ⟨a i, (hW _).2 ⟨i, rfl⟩⟩)
    ⟨fun i j hij => hinj (congrArg Subtype.val hij), fun u => ((hW u).1 u.2).imp fun i hi => Subtype.ext hi⟩
  have ha : ∀ u : W, a (eq.symm u) = u := fun u => congrArg Subtype.val (eq.apply_symm_apply u)
  letI : Fintype W := Fintype.ofEquiv J eq
  have htor : ∀ (u : W) b, u.1 b ^ (N ^ 2) = 1 := fun u b => pow_eq_one_of_kills hadj u.2.1 b
  have hG' : ∀ (u : W) b, Moves Xo (u.1 b) (F b) (G (eq.symm u) b) := fun u b => by
    have := hG (eq.symm u) b
    rwa [ha] at this
  have key : ∀ (u u' : W) {F₀ F₁ F₂ F₃ : Fin n → SecN Xo (xOf y) (N ^ 2)}, (∀ b, Moves Xo (u'.1 b) (F₀ b) (F₁ b)) →
      (∀ b, Moves Xo (u.1 b) (F₁ b) (F₂ b)) → (∀ b, Moves Xo ((u * u').1 b) (F₀ b) (F₃ b)) → Rel F₃ F₂ :=
    fun u u' _ _ _ _ h₁ h₂ h₃ => rel_of_moves hodd u.1 u'.1 (htor u) (htor u')
      (fun ε hε => hiso (eq.symm u) (eq.symm u') ε (by rw [ha, ha]; exact hε)) h₁ h₂ h₃
  have hrel : ∀ {F₀ F₁ : Fin n → SecN Xo (xOf y) (N ^ 2)}, Rel F₀ F₁ →
      hv Xo c nab y.1 (N ^ 2) F₁ P = hv Xo c nab y.1 (N ^ 2) F₀ P := by
    rintro F₀ F₁ ⟨r, h1, -, h3⟩
    rw [(hv_linear E H Dw l Xo c hbar nab hnab T.Fr y.1 n P).1 (N ^ 2) F₀ F₁ (fun b => algebraMap T.V T.Fr (r b)) h3,
      ← map_prod, h1, map_one, _root_.one_mul]
  let W₀ : Subgroup W := (kerSub Xo _ q).subgroupOf W
  have hW₀ : ∀ u : W, u ∈ W₀ → ∀ x : W, Rel (G (eq.symm (x * u))) (G (eq.symm x)) := fun u hu x =>
    key x u (fun b => hfix b _ (u.2.2 b) (by
      obtain ⟨j, hj⟩ := u.2.2 b
      exact pow_eq_one_of_coprime hk₁ (pow_eq_one_of_kills hg hu b) hj)) (hG' x) (hG' (x * u))
  have hmul : ∀ u u' : ptO Xo (xOf y) ⟶ Xo.univ.t.G, (∃ α, FormPt C u α) → (∃ α, FormPt C u' α) →
      ∃ α, FormPt C (u * u') α := by
    rintro u u' ⟨α, h⟩ ⟨α', h'⟩
    obtain ⟨δ, hδ⟩ := exists_cpt (addV B.G.F (cpt α) (cpt α'))
    exact ⟨δ, fmul u u' α α' δ h h' hδ⟩
  have hpow : ∀ u : ptO Xo (xOf y) ⟶ Xo.univ.t.G, (∃ α, FormPt C u α) → ∀ m : ℕ, ∃ α, FormPt C (u ^ m) α := by
    intro u hu m
    induction m with
    | zero => exact ⟨0, by rw [pow_zero]; exact f1⟩
    | succ m ih => rw [pow_succ]; exact hmul _ _ ih hu
  let W₁ : Subgroup W :=
    { carrier := {u | ∀ b, ∃ α, FormPt C (u.1 b) α}
      one_mem' := fun b => ⟨0, f1⟩
      mul_mem' := fun {u u'} hu hu' b => hmul _ _ (hu b) (hu' b)
      inv_mem' := fun {u} hu b => by
        have h1 : u⁻¹.1 b = u.1 b ^ (N ^ 2 - 1) :=
          inv_eq_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel hodd.pos]; exact htor u b)
        rw [h1]
        exact hpow _ (hu b) _ }
  obtain ⟨z, hz, hz'⟩ := sum_cosets W₀ W₁ (fun u => hv Xo c nab y.1 (N ^ 2) (G (eq.symm u)) P)
    (fun x u hu => (hrel (hW₀ u hu x)).symm) (fun z => ((-ρ : ℝ) : EReal) ≤ nval T.V e z)
    (fun I t z h => ReciprocityTheory.ChartRestriction.G.PullbackSections.le_nval_sum e t z _ h) (io s)
    (io (∏ τ : E →+* ℂ, embK c τ p.det ^ Dw.mult τ)) (fun x => by
      choose G' hG'' using fun (α : W₁) b =>
        (existsUnique_moves E H Dw l Xo T.Fr (xOf y) (N ^ 2) hodd (α.1.1 b) (htor α b) (G (eq.symm x) b)).1.exists
      have hr : ∀ α : W₁, Rel (G (eq.symm (α * x))) (G' α) := fun α => key α x (hG' x) (hG'' α) (hG' _)
      obtain ⟨z, hz, hz'⟩ := GlobalTheory.T.sum_harmonicValues_formalKernel_similitude E H Dw l Xo c hbar T io y C hC nab hnab e ρ w n he hB ℓ hℓ hℓu N k M p q hN
        hsim hkM hk hM W₁ (fun α => α.1.1) (Subtype.val_injective.comp Subtype.val_injective)
        (fun u => ⟨by rintro ⟨α, rfl⟩; exact ⟨α.1.2.1, α.2⟩, fun ⟨h1, h2⟩ => by
          choose α hα using h2
          exact ⟨⟨⟨u, h1, hprim α ((GlobalTheory.T.kills_formalPoints_iff_mem_coordinateKernel E H Dw l Xo c hbar T io y C B hBT n _ u α hα).1 h1) u hα⟩,
            fun b => ⟨α b, hα b⟩⟩, rfl⟩⟩)
        (G (eq.symm x)) G'
        (fun b => GlobalTheory.T.reachedSection_regular_on_integralModel E H Dw l Xo c hbar T io y C hC _ _ (Reach.move _ _ _ _ (hF b) (hG' x b))) hG''
        (fun α hα => by
          have h1 := hW₀ α hα x
          rw [_root_.mul_comm] at h1
          obtain ⟨r, h2, -, h3⟩ := (h1.symm hodd.pos).trans (hr α)
          exact ⟨r, h2, h3⟩) P s hP hPs
      refine ⟨z, hz, ?_⟩
      rw [Finset.sum_congr rfl fun α _ => (hrel (hr α)).symm]
      exact hz')
  refine ⟨z, hz, ?_⟩
  have hc : Nat.card {i : J // Kills Xo q (a i)} = Nat.card W₀ := Nat.card_congr (eq.subtypeEquiv fun i => Iff.rfl)
  rw [hc, ← hz', ← eq.sum_comp]
  simp only [Equiv.symm_apply_apply]
