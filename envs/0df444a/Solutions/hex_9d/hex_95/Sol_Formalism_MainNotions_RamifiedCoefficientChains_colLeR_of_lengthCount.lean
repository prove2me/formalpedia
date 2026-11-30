-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.colLeR_of_lengthCount
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:08:22.780196+00:00
-- url     : https://prove2.me/submissions/a6d2d1fc-5243-4d85-9e50-88dd0234b081

import Mathlib
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_d0.hex_a7.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_LagrangeIdealSgProof
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Theorems.hex_c7.hex_33.Thm_Formalism_MainNotions_RamifiedCoefficientChains_len_quot_nat
import Theorems.hex_fa.hex_25.Thm_Formalism_MainNotions_RamifiedCoefficientChains_length_le_of_filtration
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.RamifiedCoefficientChains
theorem _root_.solution [IsDomain O] [IsDiscreteValuationRing O] (hp0 : ((PD.p : ℕ) : O) ≠ 0)
    {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L) (n r m S H e e' : ℕ) (hl : 2 ≤ PD.p)
    (hLift : F.LiftF PD e')
    (hB : MassData PD F n r m ((r : ℝ) * (S : ℝ) + 2 * (m : ℝ) * cD PD.p H) e) :
    ColLeR PD F (colBd 4 (3 / 2) PD.p n r m S H e e') := by
  obtain ⟨FF, _, _, _, _, g, k, Fl, gen, hg, hr, hg4, hk3, hF0, hF, hgen, hgs, hlen, hlast⟩ := hB
  obtain ⟨kO, hkO⟩ := len_quot_nat ((PD.p : ℕ) : O) hp0
  set c : ℝ := (r : ℝ) * (S : ℝ) + 2 * (m : ℝ) * cD PD.p H with hc
  have hc0 : 0 ≤ c := by
    have hl' : (2 : ℝ) ≤ PD.p := by exact_mod_cast hl
    have : 0 ≤ cD PD.p H := by
      unfold cD
      have : 0 ≤ ((H : ℝ) + 1) / ((PD.p : ℝ) - 1) := div_nonneg (by positivity) (by linarith)
      linarith
    rw [hc]; positivity
  have hcol : F.col PD ≤ Module.length O (FF ⧸ preIm PD F g) := by
    let I' : Submodule O ↥(latticeFiniteCocycles PD T₂.L) := (F.ImF PD).comap (latticeFiniteCocycles PD T₂.L).subtype
    let ψ : FF →ₗ[O] (↥(latticeFiniteCocycles PD T₂.L) ⧸ I') := I'.mkQ.comp g
    have hker : preIm PD F g ≤ LinearMap.ker ψ := by
      intro x hx
      rw [LinearMap.mem_ker]
      exact (Submodule.Quotient.mk_eq_zero I').2 hx
    have hs : Function.Surjective ((preIm PD F g).liftQ ψ hker) := by
      intro y
      obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
      obtain ⟨x, hx⟩ := hg z
      refine ⟨Submodule.Quotient.mk x, ?_⟩
      rw [Submodule.liftQ_apply]
      refine ((Submodule.Quotient.eq I').2 ?_).symm
      exact Submodule.mem_sup_right hx
    exact Module.length_le_of_surjective _ hs
  have hb := length_le_of_filtration ((PD.p : ℕ) : O) (preIm PD F g) k Fl gen m e e' ⌊c * kO⌋₊ kO hkO hF0 hF hgen hgs
    (fun x => by
      change ((g (((PD.p : ℕ) : O) ^ e' • x) : ↥(latticeFiniteCocycles PD T₂.L)) : G → T₂.V) ∈ F.ImF PD
      rw [map_smul]
      exact hLift _ (g x).2)
    (fun i hi hig => by
      obtain ⟨L, kO', h1, h2, h3⟩ := hlen i hi hig
      have hkk : kO' = kO := by
        have : (kO' : ℕ∞) = kO := by rw [← h2, ← hkO]; rfl
        exact_mod_cast this
      subst hkk
      refine h1.trans ?_
      exact_mod_cast Nat.le_floor h3)
    (fun x hx => by
      change ((g (((PD.p : ℕ) : O) ^ e • x) : ↥(latticeFiniteCocycles PD T₂.L)) : G → T₂.V) ∈ F.ImF PD
      rw [map_smul]
      exact hlast x hx)
  have htot := hcol.trans hb
  have hne : F.col PD ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) htot
  refine ⟨(F.col PD).toNat, kO, (ENat.natCast_toNat hne).symm, hkO, ?_⟩
  have hnat : (F.col PD).toNat ≤
      Module.finrank O FF * e * kO + gen.card * (m * e' * kO) + (k - gen.card) * ⌊c * kO⌋₊ := by
    have := htot
    rw [← ENat.natCast_toNat hne] at this
    exact_mod_cast this
  have hreal : (((F.col PD).toNat : ℕ) : ℝ) ≤
      (Module.finrank O FF : ℝ) * e * kO + (gen.card : ℝ) * (m * e' * kO) +
        ((k - gen.card : ℕ) : ℝ) * (⌊c * kO⌋₊ : ℝ) := by exact_mod_cast hnat
  have hfl : ((⌊c * kO⌋₊ : ℕ) : ℝ) ≤ c * kO := Nat.floor_le (by positivity)
  have h1 : (Module.finrank O FF : ℝ) ≤ ((n : ℝ) + 1) * r := by exact_mod_cast hr
  have h2 : (gen.card : ℝ) ≤ 4 * n := by exact_mod_cast hg4
  have h3 : ((k - gen.card : ℕ) : ℝ) ≤ 3 / 2 * n := by
    have : ((k - gen.card : ℕ) : ℝ) ≤ ((3 * n / 2 : ℕ) : ℝ) := by exact_mod_cast hk3
    have h' : ((3 * n / 2 : ℕ) : ℝ) ≤ ((3 * n : ℕ) : ℝ) / 2 := by exact_mod_cast Nat.cast_div_le
    push_cast at h'
    linarith
  have t1 : (Module.finrank O FF : ℝ) * e * kO ≤ ((n : ℝ) + 1) * r * e * kO := by gcongr
  have t2 : (gen.card : ℝ) * (m * e' * kO) ≤ 4 * n * (m * e' * kO) := by gcongr
  have t3 : ((k - gen.card : ℕ) : ℝ) * (⌊c * kO⌋₊ : ℝ) ≤ 3 / 2 * n * (c * kO) := by gcongr
  unfold colBd
  rw [← hc]
  nlinarith [t1, t2, t3, hreal]
end Formalism.MainNotions.RamifiedCoefficientChains
