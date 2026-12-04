-- Prove2me | solution 1 for Formalism.L2.Ker.ti_mem_laV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:51:11.302978+00:00
-- url     : https://prove2.me/submissions/ece54f03-dafb-4fe6-bc4f-577a7c257847

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
section Jet
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {a b : ℕ}
end Jet
section Props
variable {X : Fields} (A : Amb X) {a b : ℕ} (Sall SB : Finset (HeightOneSpectrum (𝓞 X.E)))
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (mU : HeightOneSpectrum (𝓞 X.E) → X.Kˣ) (mI : SB → X.E → X.K)
  (lam : X.Tau → DomWeight a) (lam' : X.Tau → DomWeight b) (n : X.Tau → ℕ)
variable (D : ℕ)
end Props
section Chain
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
variable {u : Pr.Word} {m2 : ℕ} (T : ChTh W sel mu u m2) (b : L.β (m2 + 1)) (hY : YbHyp (R := R) sel mu cst L u m2 b)
end Chain
section Units
variable {E K : Type} [Field E] [NumberField E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
end Units
section Units2
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
end Units2
section Tests
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {a b : ℕ}
end Tests
section Tests2
variable {X : Fields} (A : Amb X) {a b : ℕ} (S : Finset (HeightOneSpectrum (𝓞 X.E)))
  (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b))
end Tests2
section Smooth
variable {ι : Type} [Fintype ι] {a b : ℕ}
end Smooth
section Final
variable {X : Fields} (A : Amb X) (a b : ℕ) (Sall : Finset (HeightOneSpectrum (𝓞 X.E))) (D : ℕ)
end Final
section Final2
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
end Final2
section QTest
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
end QTest
section ReadBack
variable {X : Fields} (A : Amb X) {a b : ℕ} (Sall SB : Finset (HeightOneSpectrum (𝓞 X.E))) (D : ℕ)
end ReadBack
section Comparison₂
variable {ι : Type} [Fintype ι] {a b : ℕ}
end Comparison₂
section Tie2
open Formalism.MainNotions
end Tie2
section NoCut
variable {X : Fields} (A : Amb X) {a b : ℕ} (Sall SB : Finset (HeightOneSpectrum (𝓞 X.E)))
end NoCut
section OnYs
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
  {u : Pr.Word} {m2 : ℕ} (T : ChTh W sel mu u m2) (b : L.β (m2 + 1)) (hY : YbHyp (R := R) sel mu cst L u m2 b)
end OnYs
section LiftAbs
variable {V : Type} [AddCommGroup V] [Module ℂ V]
end LiftAbs
section LiftLat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {a b : ℕ}
variable {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
end LiftLat
section LiftMain
variable {X : Fields} (A : Amb X) (a b : ℕ) (Sall : Finset (HeightOneSpectrum (𝓞 X.E)))
end LiftMain
section LiftMore
variable {E : Type} [Field E] [NumberField E] [StarRing E] {a b : ℕ}
end LiftMore
section LiftMore2
variable {X : Fields} (A : Amb X) (a b : ℕ) (Sall : Finset (HeightOneSpectrum (𝓞 X.E)))
end LiftMore2
section TieLat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {a b : ℕ}
variable {ι : Type} [Fintype ι] [Nonempty ι]
private theorem embH_injective_kernel_local_factors (emb : ι → E →+* ℂ) {δ : ℂ} (hδ : δ ≠ 0) {x y : HomE E a b}
    (h : embH emb δ x = embH emb δ y) : x = y := by
  obtain ⟨τ⟩ := ‹Nonempty ι›
  apply (Pi.basisFun E (Fin a)).ext
  intro j
  funext i
  have := congrFun (congrFun (congrFun h τ) i) j
  change δ * emb τ (x (Pi.single j 1) i) = δ * emb τ (y (Pi.single j 1) i) at this
  rw [Pi.basisFun_apply]
  exact (emb τ).injective (mul_left_cancel₀ hδ this)
end TieLat
section RfAbs
variable {V : Type} [AddCommGroup V] [Module ℂ V]
end RfAbs
section RfLat
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
end RfLat
section RfConc
variable {E : Type} [Field E] [NumberField E] [StarRing E] {ι : Type} [Fintype ι] [Nonempty ι] {a b : ℕ}
end RfConc
section HhLat
open scoped Pointwise
variable {E : Type} [Field E] [NumberField E] [StarRing E]
  {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
variable {a b : ℕ}
variable {ι : Type} [Fintype ι]
end HhLat
section AddAbs
variable {V : Type} [AddCommGroup V] [Module ℂ V]
end AddAbs
section AddLat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {ι : Type} [Fintype ι] {a b : ℕ}
end AddLat
section AddMain
variable {X : Fields} (A : Amb X) (a b : ℕ) (Sall : Finset (HeightOneSpectrum (𝓞 X.E))) (D : ℕ)
end AddMain
section QValU
open Formalism.UG Formalism.L2.GlobalTheoryTheory.FiltrationBoundaryCriterion.CompactFixesLatticeTheory IsDedekindDomain.HeightOneSpectrum
open scoped TensorProduct
section QU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end QU
end QValU
section QValE
open Formalism.UG Formalism.UG.P
section QEx
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {L : Type} [Field L]
end QEx
end QValE
end Formalism.L2.Ker
end
end

set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
variable {E : Type} [Field E] [NumberField E] [StarRing E] {a b : ℕ}
variable {ι : Type} [Fintype ι] [Nonempty ι]
namespace Formalism.L2.Ker
theorem _root_.solution (emb : ι → E →+* ℂ) {δ : ℂ} (hδ : δ ≠ 0) (M : Submodule (𝓞 E) (HomE E a b)) (w : HomE E a b) :
    embH emb δ w ∈ laV emb δ M ↔ w ∈ M := by
  unfold laV
  constructor
  · intro h
    obtain ⟨x, hx, hxw⟩ := AddSubgroup.mem_map.mp h
    rw [← embH_injective_kernel_local_factors emb hδ hxw]
    exact hx
  · intro hw
    exact AddSubgroup.mem_map.mpr ⟨w, hw, rfl⟩
end Formalism.L2.Ker
