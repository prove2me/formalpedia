-- Prove2me | solution 1 for GlobalTheory.TraceClassRank.rankAtPlaces_of_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:01:18.373116+00:00
-- url     : https://prove2.me/submissions/c66d0892-1ccf-445b-b8ec-233f4d19e4f9

import Mathlib
import Definitions.hex_98.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelSpanOverClasses
import Definitions.hex_ea.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TraceLatticeLeThetaLatticeAtPlace
import Theorems.hex_6a.hex_bf.Thm_GlobalTheory_TraceClassRank_isLatIn_eJ
import Theorems.hex_e7.hex_05.Thm_GlobalTheory_TraceClassRank_theta_lattice_full_rank
import Theorems.hex_2a.hex_6a.Thm_GlobalTheory_TraceClassRank_trace_lattice_le_theta_lattice_at_place
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_3b.hex_c3.Thm_GlobalTheory_OnTies_OnTie_Th0_le_ThK
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TraceClassRank
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
open GlobalTheory.FormTies GlobalTheory.OnTies
open Formalism.HermitianLatticesTheory (localization₂)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {T : HeightOneSpectrum (𝓞 D.what₂.LL) → Full D} [inst : ∀ v, Algebra (T v).J.Q.c.F D.what₂.LL]
  {R : ∀ v, RealDat D A (T v).J.Q.c.F} {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)}
  {v₀ : ∀ v (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), ((R v).MW i σ).Vec}
  {h : ∀ v, LawsP (T v).toTop} {fw : ∀ v, FWTie (T v).J (R v) κ (v₀ v)} {hinj : Function.Injective D.what₂.OtoLL} {EX : ErrX D}
  {p : HeightOneSpectrum (𝓞 D.what₂.LL) → ℕ}
  {Bs : DefBase D.what₂.LL} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {oc : OnConst}
  {O : OnObj S P oc} {ι : Bs.J → Fin D.R.m} {wL wF : ∀ i, WeightFamilies.Wt D ((ι i : ℕ) + 1)} {nT : ℕ}
  {z : ∀ v i, (Fin (O.nZ i) → D.what₂.LL) ≃ₗ[D.what₂.LL]
    D.what₂.LL ⊗[(recB (h v).toLawsCore).KO] (recB (h v).toLawsCore).Cusp ((ι i : ℕ) + 1) (κ (ι i))}
  {act : ∀ v i, P → (recB (h v).toLawsCore).Cusp ((ι i : ℕ) + 1) (κ (ι i)) →
    (recB (h v).toLawsCore).Cusp ((ι i : ℕ) + 1) (κ (ι i))}
  {inc : P →* G}
  {ℓ : ∀ v i, G → (LaMod ((T v).Q.Dw ((ι i : ℕ) + 1)) (T v).Q.l ≃ₗ[𝓞 D.host.E] LaMod ((T v).Q.Dw ((ι i : ℕ) + 1)) (T v).Q.l)}
  {U : Subgroup G} {ψ : U →* D.what₂.LLˣ} {ph : HeightOneSpectrum (𝓞 D.what₂.LL) → Bs.J → ℂ}
  {y : ∀ v i, (Fin (O.nX v i) → D.what₂.LL) ≃ₗ[D.what₂.LL] (Fin (srcDim A (ι i) ((R v).mu v) U ψ) → D.what₂.LL)}
namespace GlobalTheory.TraceClassRank
theorem _root_.solution
    (t : AtPair S fun v => ∀ i, OnTie (h v) (fw v) hinj EX (p v) (ι i) (wL i) (wF i) nT O v i (z v i) (act v i) inc (ℓ v i) U ψ
      (ph v i) (y v i))
    (ha : AtPair S fun v => ∀ i, ActionPin (h v) (fw v) (ι i) (ℓ v i))
    (hp : AtPair S fun v => ∀ i, RunPin (R v) (ι i) (κ (ι i)).n v (p v))
    (hi : Function.Injective inc) (hU : U ≤ inc.range)
    (hχ : AtPair S fun v => ∀ i (u : U), ((R v).FW (ι i)).chi u = 1)
    (hd : AtPair S fun v => ∀ i, FormsDetermined (R v) (ι i))
    (hK : LeafSpan O)
    (hM : AtPair S fun v => ∀ i, SpanOverClasses (R v) (ι i) U ψ (ph v i) v (p v))
    (hR : AtPair S fun v => ∀ i, ClassFullRank (R v) (ι i) U ψ (ph v i) v (p v))
    (hA : AtPair S fun v => ∀ i, CompareOffOwn (h v) (fw v) (ι i) (ℓ v i) U ψ (ph v i) v (p v))
    (hC : AtPair S fun v => ∀ i, CompareSpan (h v) (fw v) (ι i) (ℓ v i) U ψ (ph v i) v (p v)) :
    RankAtPlaces O := by
  have hn : ∀ v (i : Fin D.R.m), (κ i).n = D.R.nV := fun v i =>
    ((fw v).kap i (D.eTau.symm ⟨1, Subgroup.one_mem _⟩)).2.2
  intro w hw
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have t := (t w hw).1 i
    exact ⟨theta_lattice_full_rank t ((ha w hw).1 i) hi hU ((hχ w hw).1 i) ((hR w hw).1 i) ((hC w hw).1 i)
        (((hK w hw).1 i).2.1.of_le (t.Th0_le_ThK (hn w _))),
      isLatIn_eJ t ((ha w hw).1 i) hU ((hχ w hw).1 i) ((hd w hw).1 i) ((hM w hw).1 i) ((hR w hw).1 i),
      trace_lattice_le_theta_lattice_at_place t hi hU ((hp w hw).1 i) ((hA w hw).1 i)⟩
  · have t := (t w hw).2 i
    exact ⟨theta_lattice_full_rank t ((ha w hw).2 i) hi hU ((hχ w hw).2 i) ((hR w hw).2 i) ((hC w hw).2 i)
        (((hK w hw).2 i).2.1.of_le (t.Th0_le_ThK (hn w _))),
      isLatIn_eJ t ((ha w hw).2 i) hU ((hχ w hw).2 i) ((hd w hw).2 i) ((hM w hw).2 i) ((hR w hw).2 i),
      trace_lattice_le_theta_lattice_at_place t hi hU ((hp w hw).2 i) ((hA w hw).2 i)⟩
end GlobalTheory.TraceClassRank
