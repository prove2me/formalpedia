-- Prove2me | solution 1 for Formalism.IndefR.Cx.PrincipalLevelLattice.RR_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:04:11.231864+00:00
-- url     : https://prove2.me/submissions/ae430778-a5d8-4e0c-921b-865b09c2d4ef

import Mathlib
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_54.hex_42.Def_Formalism_LocalToGlobal_IndefiniteReal_PrincipalLevelLattice
import Theorems.hex_91.hex_5a.Thm_Formalism_IndefR_Cx_PrincipalLevelLattice_RR_lattice
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx Formalism.IndefR.Cx.PrincipalLevelLattice
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A) {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (b : Bool)
variable {X b} {c : ℂ →+* ℂ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (X b)
namespace Formalism.IndefR.Cx.PrincipalLevelLattice
theorem _root_.solution (hW : (lv (fc X.zs) b).WF) (h0 : X.H0) (h2 : X.H2 cr b) (hr : X.RATmu cr b)
    (x : Fin ((lv (fc X.zs) b).dQ Bs.μ0) → K) :
    x ∈ (principalHermitianLattice X cr b).L ↔ ∀ w : HeightOneSpectrum (𝓞 K), ∃ d : 𝓞 K, d ∉ w.asIdeal ∧
      d • x ∈ matLat (X.rowMat cr b (X.μ w)) ((lv (fc X.zs) b).abelian₂ (X.μ w)) := by
  have hloc := (RR_lattice X cr b hW h0 h2 hr).2
  have key : ∀ (w : HeightOneSpectrum (𝓞 K)) (L : Submodule (𝓞 K) (Fin ((lv (fc X.zs) b).dQ Bs.μ0) → K))
      (y : Fin ((lv (fc X.zs) b).dQ Bs.μ0) → K),
      y ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal L ↔ ∃ s : 𝓞 K, s ∉ w.asIdeal ∧ s • y ∈ L := fun _ _ _ => Iff.rfl
  constructor
  · intro hx w
    have h1 : x ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (principalHermitianLattice X cr b).L :=
      (key w _ x).2 ⟨1, w.asIdeal.primeCompl.one_mem, (principalHermitianLattice X cr b).L.smul_mem 1 hx⟩
    rw [hloc w] at h1
    obtain ⟨d, hd, hdx⟩ := (key w _ x).1 h1
    exact ⟨d, hd, hdx⟩
  · intro hx
    by_contra hxL
    let I : Ideal (𝓞 K) := Submodule.comap (LinearMap.toSpanSingleton (𝓞 K) _ x) (principalHermitianLattice X cr b).L
    have hmem : ∀ r : 𝓞 K, r ∈ I ↔ r • x ∈ (principalHermitianLattice X cr b).L := fun r => Iff.rfl
    have hI : I ≠ ⊤ := by
      intro h
      apply hxL
      have h1 : (1 : 𝓞 K) ∈ I := h ▸ Submodule.mem_top
      simpa using (hmem 1).mp h1
    obtain ⟨p, hp, hIp⟩ := Ideal.exists_le_maximal I hI
    have hpb : p ≠ ⊥ := by
      intro hb
      subst hb
      exact NumberField.RingOfIntegers.not_isField K (Ring.isField_iff_maximal_bot.2 hp)
    let w : HeightOneSpectrum (𝓞 K) := ⟨p, hp.isPrime, hpb⟩
    obtain ⟨d, hd, hdx⟩ := hx w
    have h1 : x ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (matLat (X.rowMat cr b (X.μ w)) ((lv (fc X.zs) b).abelian₂ (X.μ w))) :=
      (key w _ x).2 ⟨d, hd, hdx⟩
    rw [← hloc w] at h1
    obtain ⟨s, hs, hsx⟩ := (key w _ x).1 h1
    exact hs (hIp ((hmem s).2 hsx))
end Formalism.IndefR.Cx.PrincipalLevelLattice
