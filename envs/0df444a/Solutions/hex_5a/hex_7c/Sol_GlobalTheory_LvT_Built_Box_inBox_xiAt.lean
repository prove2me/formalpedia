-- Prove2me | solution 1 for GlobalTheory.LvT.Built.Box.inBox_xiAt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:41:34.889526+00:00
-- url     : https://prove2.me/submissions/5970a360-5e57-4530-8109-2f76fff87ea4

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_29.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_BadPrimeNormPrimeNeLevelPrime
import Definitions.hex_cd.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumSupportDivLatticeFinal
import Definitions.hex_83.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntAtOfLocTop
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_6f.hex_8a.Thm_GlobalTheory_ColPeriod_T_mem_of_piT_mem
import Theorems.hex_09.hex_da.Thm_GlobalTheory_ColPeriod_awayAt_inFr
import Theorems.hex_f2.hex_44.Thm_GlobalTheory_ColPeriod_exists_of_mem_mulLat
import Theorems.hex_5e.hex_c9.Thm_GlobalTheory_ColPeriod_isFrames_frsF
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_ColPeriod_mem_divs
import Theorems.hex_a8.hex_3e.Thm_GlobalTheory_ColPeriod_phiT_add
import Theorems.hex_cb.hex_5b.Thm_GlobalTheory_LvT_Built_Box_intAt_of_xiAt
import Theorems.hex_ed.hex_05.Thm_GlobalTheory_LvT_Built_Box_pow_dvd_cA
import Theorems.hex_5e.hex_d7.Thm_GlobalTheory_LvT_Built_IsTerm_exists_local
import Theorems.hex_ee.hex_c7.Thm_GlobalTheory_LvT_Built_IsTerm_exists_place
import Theorems.hex_93.hex_31.Thm_GlobalTheory_LvT_Built_IsTerm_muqUnit_of_tied
import Theorems.hex_c2.hex_59.Thm_GlobalTheory_SuppTop_intAt_nat
import Theorems.hex_86.hex_90.Thm_GlobalTheory_SuppTop_smul_mem_of_inFr
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker
section Chain
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
variable {sel mu L}
end Chain
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker
section Chain
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
variable {sel mu L}
end Chain
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker
section Chain
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
section Unfold
variable {u : Pr.Word} {i : ℕ} {b : Idx sel mu L i} {b' : Idx sel mu L (i + 1)}
end Unfold
end Chain
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker
section Chain
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
section UnfoldLast
variable {u : Pr.Word} {n : ℕ} {b : Idx sel mu L (n + 1)} {b' : Idx sel mu L (n + 1 + 1)} (h : n + 1 + 1 = R.m)
  (p : PtAt R sel mu cst u (n + 1)) (p' : PtAt R sel mu cst u (n + 1 + 1))
end UnfoldLast
end Chain
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker
section Chain
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
section Unfold
variable {u : Pr.Word} {i : ℕ} {b : Idx sel mu L i} {b' : Idx sel mu L (i + 1)}
end Unfold
end Chain
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker
section Chain
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
section Unfold
variable {u : Pr.Word} {i : ℕ} {b : Idx sel mu L i} {b' : Idx sel mu L (i + 1)}
end Unfold
end Chain
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker
section Chain
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
end Chain
end GlobalTheory.Mem.Col2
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
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.Box
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Col2
open GlobalTheory.ColPeriod GlobalTheory.LvT.Built.IsTerm
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))}
  {G : ChGlob X R.m} {m2 : ℕ} {u : Pr.Word}
theorem solution : ∀ (X : Fields) (Pr : Primes X) (R : Ranks) (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S : Set ℕ) (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))) (G : ChGlob X R.m) (m2 : ℕ) (u : Pr.Word) (i : ℕ), X.Ok → Pr.Ok → IsSel X sel → Pr.T u ∈ S → (∀ k, Pr.g k ∈ S) → L.Ok Ch sel mu cst G m2 → i < R.m → (∃ (σ₀ : X.K →+* ℂ) (e : Fin R.m → X.Tau → ℚ) (m0 : Fin R.m → Formalism.L2.Host.HChar X.E) (eta : Formalism.L2.Host.HChar X.E), Ch.Tied σ₀ e m0 eta) → ∀ (b : Idx sel mu L i) (b' : Idx sel mu L (i + 1)) (p : PtAt R sel mu cst u i) (p' : PtAt R sel mu cst u (i + 1)), GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree.InBox (Sall sel mu u) (cAof sel mu cst) (cBof sel mu cst u) p.1.1.deco.1.N p'.1.1.deco.1.N (xiAt Ch sel mu cst L u i b b' p p') := by
  classical
  rintro X Pr R Ch sel S mu cst L G m2 u i hX hPr hsel hS hg hL hi ⟨σ₀, e, m0, eta, ht⟩ b b' p p'
  refine ⟨fun x hx P hP y hy => ?_, fun x y hy => ?_⟩
  · change ((cAof sel mu cst : ℕ) : 𝓞 X.E) • x y ∈ _
    have hP' : P ∈ Pr.vT u ∨ P ∈ rowSG Pr sel mu := by
      unfold Sall at hP
      exact Finset.mem_union.1 hP
    rcases hP' with hP | hP
    · exact Submodule.smul_mem _ _ (phiT_of_xiAt_ne_zero Ch sel mu cst L hx ⟨P, hP⟩ y hy).1
    · obtain ⟨k, hk⟩ : qOf P ^ cst.A ∣ cAof sel mu cst :=
        pow_dvd_cA ⟨P, hP⟩
      have h := GlobalTheory.SuppTop.smul_mem_of_inFr P _ _ _ _ (isFrames_frsF p.1.1 ⟨P, hP⟩) (isFrames_frsF p'.1.1 ⟨P, hP⟩)
        (cAof sel mu cst) x (fun s l => by
          have h4 := (GlobalTheory.SuppTop.intAt_nat P k).mul (intAt_of_xiAt hL hi hx ⟨P, hP⟩ s l)
          rw [hk, Nat.cast_mul, Nat.cast_pow, mul_comm _ (k : X.E), mul_assoc]
          exact h4) y hy
      simpa [Nat.cast_smul_eq_nsmul] using h
  · obtain ⟨Φ, hΦ⟩ := exists_local hX hPr hsel hS hL (muqUnit_of_tied hX hPr hsel hS hg hL ht) hi b b'
    obtain ⟨w, hw⟩ := exists_place X.K (hPr.T_prime u)
    rw [(hΦ p p').1, (hΦ p p').1]
    congr 1
    · exact phiT_add _ p'.1.1.deco.2 (T := Pr.T u) (fun Q => T_mem_of_piT_mem hPr u (GlobalTheory.ColPeriod.mem_divs Q.2)) x fun Q =>
        exists_of_mem_mulLat (Dvd.intro _ rfl) hy (Finset.mem_union_left _ Q.2)
    · refine Finset.prod_congr rfl fun P _ => ?_
      have hdv : qOf P.1 ^ cst.B ∣ cBof sel mu cst u :=
        Dvd.dvd.mul_left (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ P)) _) _
      obtain ⟨z, hz, rfl⟩ := exists_of_mem_mulLat hdv hy (Finset.mem_union_right _ P.2)
      rw [Nat.cast_pow]
      exact (awayAt_inFr (isFrames_frsF p.1.1 P) (isFrames_frsF p'.1.1 P) ((hΦ p p').2 P w hw)).2 x z hz
