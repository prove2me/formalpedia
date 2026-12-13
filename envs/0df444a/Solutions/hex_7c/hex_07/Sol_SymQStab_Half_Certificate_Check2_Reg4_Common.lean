-- Prove2me | solution 1 for SymQStab.Half.Certificate.Check2_Reg4_Common
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:00:54.156128+00:00
-- url     : https://prove2.me/submissions/68b29e14-84e8-4bb4-a137-dfd0cf8bc959


/-
Copyright 2026 Google LLC.
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Adapted the released assembly to use the registered certificate lemmas.

Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
import Theorems.hex_ab.hex_1e.Thm_SymQStab_Half_Certificate_Check2_Reg123_Ball
import Theorems.hex_63.hex_1f.Thm_SymQStab_Half_Certificate_Kernel_Check0
import Definitions.hex_c5.hex_ab.Def_YuHalf_Profile_IsoHelpers
import Definitions.hex_6e.hex_59.Def_YuHalf_Kernel_Defs
import Definitions.hex_09.hex_49.Def_YuHalf_Cert_YTableP3
import Definitions.hex_19.hex_cb.Def_YuHalf_Cert_Ball96Sound
import Definitions.hex_77.hex_43.Def_YuHalf_Cert_JetSound
import Definitions.hex_a6.hex_d3.Def_YuHalf_Cert_Check0Eval
import Definitions.hex_b7.hex_fd.Def_YuHalf_Cert_Check1Eval
import Definitions.hex_12.hex_ae.Def_YuHalf_Cert_Check2Eval
import Definitions.hex_4b.hex_46.Def_YuHalf_Cert_Check3Eval
import Definitions.hex_a2.hex_0a.Def_YuHalf_Cert_Check4Eval
import Definitions.hex_96.hex_f7.Def_QStab_Stage2_Induction
import Definitions.hex_76.hex_c3.Def_QStab_Stage1_Hull
import Definitions.hex_be.hex_ab.Def_YuHalf_Interface_Kernel_Check0
import Definitions.hex_47.hex_f4.Def_YuHalf_Interface_Profile_IsoProfile
import Definitions.hex_46.hex_2d.Def_YuHalf_Interface_Profile_Check1
import Definitions.hex_98.hex_01.Def_YuHalf_Interface_Check2_Reg123_Ball
import Definitions.hex_8a.hex_58.Def_YuHalf_Interface_Check2_Regions123
import Definitions.hex_1d.hex_3d.Def_YuHalf_Interface_Check2_Reg4_Common
import Definitions.hex_3f.hex_e7.Def_YuHalf_Interface_Duality_CSReduction
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval
open YuHalf.Kernel
open YuHalf.Check2

namespace YuHalf.Kernel
open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check0Eval
private theorem G_kern_strictConcaveOn : (StrictConcaveOn ℝ (Set.Icc 0 1) G_kern) := SymQStab.Half.Certificate.Kernel_Check0.2.2.2.2.2.1
private theorem KOde_ge_one : (∀ {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 16), 1 ≤ KOde_real d) := SymQStab.Half.Certificate.Kernel_Check0.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem KOde_strictMonoOn : (StrictMonoOn KOde_real (Set.Icc 0 (1 / 16))) := SymQStab.Half.Certificate.Kernel_Check0.2.2.2.2.2.2.2.2.2.2.2.1
private theorem dOverS2_strictMonoOn : (StrictMonoOn dOverS2_real (Set.Icc 0 (1 / 16))) := SymQStab.Half.Certificate.Kernel_Check0.2.2.2.2.2.2.2.2.2.2.2.2.2.1
end YuHalf.Kernel

namespace YuHalf.Check2
open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval
open YuHalf.Kernel
private theorem B.lbOf_le_mid : (∀ (a : B), a.lbOf ≤ a.mid) := SymQStab.Half.Certificate.Check2_Reg123_Ball.1
private theorem B.mid_le_ubOf : (∀ (a : B), a.mid ≤ a.ubOf) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.1
private theorem BExact.midPt : (∀ {a b : B} (ha : BExact a) (hb : BExact b), BExact (B.midPt a b)) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem BExact.midPt_bounds : (∀ {a b : B} (hle : a.mid ≤ b.mid), a.mid ≤ (B.midPt a b).mid ∧ (B.midPt a b).mid ≤ b.mid) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem BExact.upperBall : (∀ {a : B} (hok : a.ok = true), BExact a.upperBall) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem Bin_lbOf : (∀ (a : B), Bin a a.lbOf) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.1
private theorem Bmem_lbOf : (∀ (a : B), Bmem a a.lbOf) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.1
private theorem Bmem_ubOf : (∀ (a : B), Bmem a a.ubOf) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.1
end YuHalf.Check2

namespace YuHalf.Check2

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval
open YuHalf.Kernel

/-! ## 1. Ball Endpoint Memberships & `.ok` Extractors -/

theorem Bin_mid (a : B) : Bin a a.mid :=
  (Bin_iff_Icc a a.mid).mpr ⟨B.lbOf_le_mid a, B.mid_le_ubOf a⟩

theorem Bmem_mid (a : B) : Bmem a a.mid :=
  Bmem_of_Bin (Bin_mid a)

theorem Bmem_fourL : Bmem fourL (4 * cL_real) :=
  Bmem_mul Bmem_four Bmem_cL

theorem Bmem_bsel {c : Bool} {t e : B} {x : ℝ} (ht : Bmem t x) (he : Bmem e x) :
    Bmem (bsel c t e) x := by
  cases c <;> assumption

theorem B.pos_ok {a : B} (h : B.pos a = true) : a.ok = true :=
  (band_eq_true_iff.mp h).1

theorem B.lt_ok {a b : B} (h : B.lt a b = true) : a.ok = true ∧ b.ok = true :=
  band_eq_true_iff.mp (band_eq_true_iff.mp h).1

theorem B.le_ok {a b : B} (h : B.le a b = true) : a.ok = true ∧ b.ok = true :=
  band_eq_true_iff.mp (band_eq_true_iff.mp h).1

private theorem mk_ok_eq (m r : ℕ) (k : Bool) : (B.mk m r k).ok = k := rfl

private theorem fromNonnegBounds_eq_mk (lo hi : ℕ) (k : Bool) :
    B.fromNonnegBounds lo hi k =
      B.mk (Nat.add B.cO (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1))
        (B.natMax
          (Nat.sub (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1) lo)
          (Nat.sub hi (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1)))
        k := rfl

private theorem fromNonnegBounds_ok_eq (lo hi : ℕ) (k : Bool) :
    (B.fromNonnegBounds lo hi k).ok = k :=
  (congrArg B.ok (fromNonnegBounds_eq_mk lo hi k)).trans (mk_ok_eq _ _ _)

private theorem bsel_ok_same (c : Bool) (x y : B) (k : Bool) (hx : x.ok = k) (hy : y.ok = k) :
    (bsel c x y).ok = k := by
  cases c
  · exact hy
  · exact hx

private theorem mulNonnegR_eq_bsel (a b : B) (k : Bool) :
    B.mulNonnegR a b k =
      bsel (bor (Nat.beq (B.hiNat a) 0) (Nat.beq (B.hiNat b) 0))
        ⟨B.cO, 0, k⟩
        (B.fromNonnegBounds
          (Nat.shiftRight (Nat.mul (B.loNat a) (B.loNat b)) 96)
          (Nat.add (Nat.shiftRight (Nat.mul (B.hiNat a) (B.hiNat b)) 96) 1)
          k) := rfl

private theorem mulNonnegR_ok_eq (a b : B) (k : Bool) : (B.mulNonnegR a b k).ok = k :=
  (congrArg B.ok (mulNonnegR_eq_bsel a b k)).trans
    (bsel_ok_same _ _ _ k rfl (fromNonnegBounds_ok_eq _ _ k))

private theorem mulR_ok_eq (a b : B) (k : Bool) : (B.mulR a b k).ok = k :=
  mk_ok_eq _ _ k

private theorem sqR_eq_bsel (a : B) (k : Bool) :
    B.sqR a k =
      bsel (Nat.beq (Nat.add (B.am a) a.R) 0)
        ⟨B.cO, 0, k⟩
        (B.fromNonnegBounds
          (Nat.shiftRight (Nat.mul (Nat.sub (B.am a) a.R) (Nat.sub (B.am a) a.R)) 96)
          (Nat.add (Nat.shiftRight (Nat.mul (Nat.add (B.am a) a.R) (Nat.add (B.am a) a.R)) 96) 1)
          k) := rfl

private theorem sqR_ok_eq (a : B) (k : Bool) : (B.sqR a k).ok = k :=
  (congrArg B.ok (sqR_eq_bsel a k)).trans
    (bsel_ok_same _ _ _ k rfl (fromNonnegBounds_ok_eq _ _ k))

theorem B.add_ok {a b : B} (h : (B.add a b).ok = true) : a.ok = true ∧ b.ok = true :=
  band_eq_true_iff.mp h

theorem B.sub_ok {a b : B} (h : (B.sub a b).ok = true) : a.ok = true ∧ b.ok = true :=
  band_eq_true_iff.mp h

theorem B.neg_ok {a : B} (h : (B.neg a).ok = true) : a.ok = true := h

theorem B.mul_ok {a b : B} (h : (B.mul a b).ok = true) : a.ok = true ∧ b.ok = true := by
  have heq : (B.mul a b).ok = band a.ok b.ok :=
    bsel_ok_same _ _ _ (band a.ok b.ok) (mulNonnegR_ok_eq a b _) (mulR_ok_eq a b _)
  exact band_eq_true_iff.mp (heq ▸ h)

theorem B.inv_ok {a : B} (h : (B.inv a).ok = true) : a.ok = true :=
  (band_eq_true_iff.mp h).1

theorem B.div_ok {a b : B} (h : (B.div a b).ok = true) : a.ok = true ∧ b.ok = true := by
  obtain ⟨ha, hb⟩ := B.mul_ok h
  exact ⟨ha, B.inv_ok hb⟩

theorem B.sq_ok {a : B} (h : (B.sq a).ok = true) : a.ok = true := by
  rw [B.sq, sqR_ok_eq] at h
  exact h

theorem B.hull_ok {a b : B} (h : (B.hull a b).ok = true) : a.ok = true ∧ b.ok = true :=
  band_eq_true_iff.mp h

theorem B.max_ok {a b : B} (h : (B.max a b).ok = true) : a.ok = true ∧ b.ok = true :=
  band_eq_true_iff.mp h

theorem B.min_ok {a b : B} (h : (B.min a b).ok = true) : a.ok = true ∧ b.ok = true :=
  band_eq_true_iff.mp h

theorem B.absMax_ok {a : B} (h : a.absMax.ok = true) : a.ok = true := by
  rwa [(B.absMax_spec (Bin_lbOf a)).1] at h

theorem B.lowerBall_ok {a : B} (h : a.lowerBall.ok = true) : a.ok = true := by
  rwa [(B.lowerBall_spec a).1] at h

theorem B.upperBall_ok {a : B} (h : a.upperBall.ok = true) : a.ok = true := by
  rwa [(B.upperBall_spec a).1] at h

private theorem jet2_mul_c1_ok_left {ja jb : Jet2} (h : (Jet2.mul ja jb).c1.ok = true) :
    ja.c0.ok = true :=
  (B.mul_ok (B.add_ok h).1).1

private theorem jet2_scale_c0_ok {s : B} {ja : Jet2} (h : (Jet2.scale s ja).c0.ok = true) :
    ja.c0.ok = true :=
  (B.mul_ok h).2

private theorem jet2_addConst_c0_ok {s : B} {ja : Jet2} (h : (Jet2.addConst s ja).c0.ok = true) :
    ja.c0.ok = true :=
  (B.add_ok h).2

private theorem jet2_add_c0_ok_right {ja jb : Jet2} (h : (Jet2.add ja jb).c0.ok = true) :
    jb.c0.ok = true :=
  (B.add_ok h).2

theorem ubOf_lt_one_of_GDerivPt_ok {p : B} (hok : (GDerivPt p).ok = true) : p.ubOf < 1 := by
  unfold GDerivPt at hok
  split_ifs at hok with h0 h16
  · have heq := B.exactEq_sound h0 (Bmem_ubOf p) Bmem_zero
    linarith
  · have hle := B.le_sound h16 (Bmem_ubOf p) (Bmem_ofRat 1 16)
    linarith
  · have hsom : (B.sqrt (B.sub B.one p)).ok = true :=
      jet2_add_c0_ok_right (jet2_addConst_c0_ok (jet2_scale_c0_ok (jet2_mul_c1_ok_left hok)))
    have hband : band (B.sub B.one p).ok (B.sqrtV (B.sub B.one p)) = true := hsom
    obtain ⟨hsub_ok, hsqrtV⟩ := band_eq_true_iff.mp hband
    have hmem : Bmem (B.sub B.one p) (1 - p.ubOf) := Bmem_sub Bmem_one (Bmem_ubOf p)
    have hpos := pos_of_sqrtV hsqrtV (hmem hsub_ok)
    linarith

theorem ubOf_lt_one_of_GDerivSafe_ok {pLo pHi : B} (hok : (GDerivSafe pLo pHi).ok = true) :
    pHi.ubOf < 1 :=
  ubOf_lt_one_of_GDerivPt_ok (B.hull_ok hok).1

/-! ## 2. Nonnegative Lower Bounds (`0 ≤ a.lbOf`) -/

theorem lbOf_nonneg_iff (a : B) : 0 ≤ a.lbOf ↔ B.cO + a.R ≤ a.M := by
  unfold B.lbOf B.mid B.rad
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hO : ((B.cO : ℕ) : ℝ) = 2 ^ 192 := by unfold B.cO; norm_num
  constructor
  · intro h
    have h1 : (2 : ℝ) ^ 192 + a.R ≤ a.M := by
      have : 0 ≤ (a.M : ℝ) - 2 ^ 192 - a.R := by
        have := mul_nonneg h hS.le
        have eq : ((a.M : ℝ) - 2 ^ 192) / 2 ^ 96 * 2 ^ 96 - (a.R : ℝ) / 2 ^ 96 * 2 ^ 96 =
            (a.M : ℝ) - 2 ^ 192 - a.R := by field_simp
        linarith
      linarith
    rw [← hO] at h1
    exact_mod_cast h1
  · intro h
    have h1 : (2 : ℝ) ^ 192 + a.R ≤ a.M := by rw [← hO]; exact_mod_cast h
    have hsub : 0 ≤ (a.M : ℝ) - 2 ^ 192 - a.R := by linarith
    have eq : ((a.M : ℝ) - 2 ^ 192) / 2 ^ 96 - (a.R : ℝ) / 2 ^ 96 =
        ((a.M : ℝ) - 2 ^ 192 - a.R) / 2 ^ 96 := by ring
    rw [eq]
    exact div_nonneg hsub hS.le

theorem lbOf_add_nonneg {a b : B} (ha : 0 ≤ a.lbOf) (hb : 0 ≤ b.lbOf) :
    0 ≤ (B.add a b).lbOf := by
  rw [lbOf_nonneg_iff] at ha hb ⊢
  unfold B.add B.addR
  dsimp only [Nat.add_eq, Nat.sub_eq]
  omega

theorem lbOf_fromNonnegBounds_nonneg {lo hi : Nat} (hle : lo ≤ hi) (k : Bool) :
    0 ≤ (B.fromNonnegBounds lo hi k).lbOf := by
  rw [lbOf_nonneg_iff]
  unfold B.fromNonnegBounds B.natMax
  dsimp only
  set mid := Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1
  have hmid : mid = (lo + hi + 1) / 2 := by
    simp [mid, Nat.shiftRight_eq_div_pow]
  cases hblt : Nat.blt (Nat.sub mid lo) (Nat.sub hi mid)
  · simp only [bsel_false, Nat.add_eq, Nat.sub_eq]
    omega
  · simp only [bsel_true, Nat.add_eq, Nat.sub_eq]
    have hlt := Eq.mp Nat.blt_eq hblt
    simp only [Nat.sub_eq] at hlt
    omega

private theorem shiftRight_mono (k : Nat) {x y : Nat} (h : x ≤ y) :
    Nat.shiftRight x k ≤ Nat.shiftRight y k := by
  rw [show Nat.shiftRight x k = x / 2 ^ k from Nat.shiftRight_eq_div_pow x k,
      show Nat.shiftRight y k = y / 2 ^ k from Nat.shiftRight_eq_div_pow y k]
  exact Nat.div_le_div_right h

theorem lbOf_mul_nonneg {a b : B} (ha : 0 ≤ a.lbOf) (hb : 0 ≤ b.lbOf) :
    0 ≤ (B.mul a b).lbOf := by
  have ha' := (lbOf_nonneg_iff a).mp ha
  have hb' := (lbOf_nonneg_iff b).mp hb
  have hna : B.isNonnegRaw a = true := by
    unfold B.isNonnegRaw
    cases h : Nat.blt a.M (Nat.add B.cO a.R)
    · rfl
    · exfalso; have := Eq.mp Nat.blt_eq h; simp only [Nat.add_eq] at this; omega
  have hnb : B.isNonnegRaw b = true := by
    unfold B.isNonnegRaw
    cases h : Nat.blt b.M (Nat.add B.cO b.R)
    · rfl
    · exfalso; have := Eq.mp Nat.blt_eq h; simp only [Nat.add_eq] at this; omega
  unfold B.mul
  dsimp only []
  rw [hna, hnb]
  have hband : band true true = true := rfl
  rw [hband, bsel_true, mulNonnegR_eq_bsel]
  cases hc : bor (Nat.beq (B.hiNat a) 0) (Nat.beq (B.hiNat b) 0)
  · rw [bsel_false]
    apply lbOf_fromNonnegBounds_nonneg
    unfold B.loNat B.hiNat
    simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
    have h1 : a.M - (B.cO + a.R) ≤ a.M + a.R - B.cO := by omega
    have h2 : b.M - (B.cO + b.R) ≤ b.M + b.R - B.cO := by omega
    have hmul : (a.M - (B.cO + a.R)) * (b.M - (B.cO + b.R)) ≤
        (a.M + a.R - B.cO) * (b.M + b.R - B.cO) := Nat.mul_le_mul h1 h2
    exact (shiftRight_mono 96 hmul).trans (Nat.le_succ _)
  · rw [bsel_true, lbOf_nonneg_iff]
    dsimp only []
    omega

/-! ## 3. Exact-Radius Balls & `d`-Band Invariants Across `C2Cover` -/




theorem ExactPt.lbOf_eq_mid {a : B} (h : ExactPt a) : a.lbOf = a.mid := by
  unfold B.lbOf B.rad; rw [h.1]; simp

theorem ExactPt.ubOf_eq_mid {a : B} (h : ExactPt a) : a.ubOf = a.mid := by
  unfold B.ubOf B.rad; rw [h.1]; simp

theorem ExactPt.lbOf_eq_ubOf {a : B} (h : ExactPt a) : a.lbOf = a.ubOf := by
  rw [h.lbOf_eq_mid, h.ubOf_eq_mid]

theorem ExactPt.midPt {a b : B} (ha : ExactPt a) (hb : ExactPt b) :
    ExactPt (B.midPt a b) := by
  refine ⟨rfl, ?_⟩
  simp [B.midPt, ha.2, hb.2, band]

theorem ExactPt.midPt_bounds {a b : B} {u : ℝ} (ha : ExactPt a) (hb : ExactPt b)
    (hlo : a.lbOf ≤ u) (hhi : u ≤ b.ubOf) :
    a.lbOf ≤ (B.midPt a b).mid ∧ (B.midPt a b).mid ≤ b.ubOf := by
  rw [ha.lbOf_eq_mid] at hlo ⊢
  rw [hb.ubOf_eq_mid] at hhi ⊢
  have hle : a.mid ≤ b.mid := hlo.trans hhi
  unfold B.mid at hle ⊢
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hM_real : (a.M : ℝ) ≤ (b.M : ℝ) := by
    have := mul_le_mul_of_nonneg_right hle hS.le
    have ea : ((a.M : ℝ) - 2 ^ 192) / 2 ^ 96 * 2 ^ 96 = (a.M : ℝ) - 2 ^ 192 := by field_simp
    have eb : ((b.M : ℝ) - 2 ^ 192) / 2 ^ 96 * 2 ^ 96 = (b.M : ℝ) - 2 ^ 192 := by field_simp
    linarith
  have hM : a.M ≤ b.M := by exact_mod_cast hM_real
  unfold B.midPt
  dsimp only []
  have hsh : Nat.shiftRight (Nat.add a.M b.M) 1 = (a.M + b.M) / 2 := by
    simp only [Nat.add_eq]
    exact Nat.shiftRight_eq_div_pow _ 1
  rw [hsh]
  have hm1 : a.M ≤ (a.M + b.M) / 2 := by omega
  have hm2 : (a.M + b.M) / 2 ≤ b.M := by omega
  have hm1' : (a.M : ℝ) ≤ (((a.M + b.M) / 2 : ℕ) : ℝ) := by exact_mod_cast hm1
  have hm2' : (((a.M + b.M) / 2 : ℕ) : ℝ) ≤ (b.M : ℝ) := by exact_mod_cast hm2
  constructor <;> exact div_le_div_of_nonneg_right (by linarith) hS.le

private def negUlpBall : B := ⟨B.cO - 1, 0, true⟩

private theorem KOdeArb_negUlp_mem_one : Bmem (KOdeArb negUlpBall) 1 := by
  apply Bmem_of_Bin
  rw [Bin_iff_scaled]
  have hM : (KOdeArb negUlpBall).M = B.cO + B.cS := by decide +kernel
  have hR : (KOdeArb negUlpBall).R = 4 := by decide +kernel
  rw [hM, hR]
  have hO : ((B.cO : ℕ) : ℝ) = 2 ^ 192 := by unfold B.cO; norm_num
  have hS : ((B.cS : ℕ) : ℝ) = 2 ^ 96 := by unfold B.cS; norm_num
  push_cast
  rw [hO, hS]
  norm_num




private structure RawDInv (dlB dhB : B) (d : ℝ) : Prop where
  exact_dl : ExactPt dlB
  exact_dh : ExactPt dhB
  dl_le_d  : dlB.lbOf ≤ d
  d_le_dh  : d ≤ dhB.ubOf
  dh_le    : dhB.ubOf ≤ 1 / 16
  dl_cases : 0 ≤ dlB.lbOf ∨ dlB = negUlpBall

private theorem dOverS2Arb_neg_mem (dlB : B) (hdl : dlB.lbOf ≤ 0) :
    Bmem (dOverS2Arb dlB) (1 / 4) := by
  unfold dOverS2Arb
  split_ifs with heq
  · simpa using Bmem_ofRat 1 4
  · have hmem : Bmem dlB dlB.lbOf := Bmem_lbOf dlB
    have hsq0 : Real.sqrt dlB.lbOf = 0 := Real.sqrt_eq_zero_of_nonpos hdl
    have h1 : Bmem (B.sqrtNonneg dlB) 0 := hsq0 ▸ Bmem_sqrtNonneg hmem
    have h2 : Bmem (B.add B.one (B.sqrtNonneg (B.sub B.one dlB)))
        (1 + Real.sqrt (1 - dlB.lbOf)) :=
      Bmem_add Bmem_one (Bmem_sqrtNonneg (Bmem_sub Bmem_one hmem))
    have h3 : Bmem (B.div (B.sqrtNonneg dlB) (B.add B.one (B.sqrtNonneg (B.sub B.one dlB)))) 0 := by
      simpa [zero_div] using Bmem_div h1 h2
    have h4 : Bmem (B.sub B.one
        (B.div (B.sqrtNonneg dlB) (B.add B.one (B.sqrtNonneg (B.sub B.one dlB))))) 1 := by
      simpa [sub_zero] using Bmem_sub Bmem_one h3
    have h5 : Bmem (B.sq (B.sub B.one
        (B.div (B.sqrtNonneg dlB) (B.add B.one (B.sqrtNonneg (B.sub B.one dlB)))))) 1 := by
      simpa [one_pow] using Bmem_sq h4
    simpa [mul_one] using Bmem_div Bmem_one (Bmem_mul Bmem_four h5)

private theorem RawDInv.toLeafDBounds {dlB dhB : B} {d : ℝ}
    (h : RawDInv dlB dhB d) (hd0 : 0 < d) (hdMax : d ≤ 1 / 20) :
    LeafDBounds dlB dhB d := by
  have hd16 : d ≤ 1 / 16 := by linarith
  have hdHalf : d ≤ 1 / 2 := by linarith
  refine ⟨h.exact_dl, h.exact_dh, h.dl_le_d, h.d_le_dh, lt_of_lt_of_le hd0 h.d_le_dh, h.dh_le,
    ?_, ?_⟩
  · rcases h.dl_cases with hnn | rfl
    · refine ⟨dOverS2_real dlB.lbOf,
        Bmem_dOverS2Arb (Bmem_lbOf dlB) hnn (h.dl_le_d.trans hdHalf),
        by unfold dOverS2_real; positivity, ?_⟩
      rw [← dOverS2_real_eq hd0 hdHalf]
      exact dOverS2_strictMonoOn.monotoneOn ⟨hnn, h.dl_le_d.trans hd16⟩ ⟨hd0.le, hd16⟩ h.dl_le_d
    · refine ⟨1 / 4, dOverS2Arb_neg_mem negUlpBall ?_, by norm_num, ?_⟩
      · unfold negUlpBall B.lbOf B.mid B.rad B.cO; norm_num
      · rw [← dOverS2_real_eq hd0 hdHalf]
        have h0 : dOverS2_real 0 = 1 / 4 := by unfold dOverS2_real; simp
        rw [← h0]
        exact (dOverS2_strictMonoOn ⟨le_rfl, by norm_num⟩ ⟨hd0.le, hd16⟩ hd0).le
  · rcases h.dl_cases with hnn | rfl
    · refine ⟨KOde_real dlB.lbOf,
        Bmem_KOdeArb (Bmem_lbOf dlB) hnn (h.dl_le_d.trans hdHalf),
        lt_of_lt_of_le zero_lt_one (KOde_ge_one hnn (h.dl_le_d.trans hd16)) |>.le, ?_⟩
      rw [← KOde_real_eq hd0 hdHalf]
      exact KOde_strictMonoOn.monotoneOn ⟨hnn, h.dl_le_d.trans hd16⟩ ⟨hd0.le, hd16⟩ h.dl_le_d
    · refine ⟨1, KOdeArb_negUlp_mem_one, by norm_num, ?_⟩
      rw [← KOde_real_eq hd0 hdHalf]
      exact KOde_ge_one hd0.le hd16

private theorem RawDInv.split {dlB dhB : B} {d : ℝ}
    (h : RawDInv dlB dhB d) (hd0 : 0 < d) :
    let m2 := B.midPt dlB dhB
    (d ≤ m2.ubOf → RawDInv dlB m2 d) ∧
    (m2.lbOf ≤ d → RawDInv m2 dhB d) := by
  intro m2
  have hm_ex : ExactPt m2 := h.exact_dl.midPt h.exact_dh
  have hm_bds := h.exact_dl.midPt_bounds h.exact_dh h.dl_le_d h.d_le_dh
  constructor
  · intro hdm
    refine ⟨h.exact_dl, hm_ex, h.dl_le_d, hdm, ?_, h.dl_cases⟩
    rw [hm_ex.ubOf_eq_mid]
    exact hm_bds.2.trans h.dh_le
  · intro hmd
    refine ⟨hm_ex, h.exact_dh, hmd, h.d_le_dh, h.dh_le, Or.inl ?_⟩
    rcases h.dl_cases with hnn | rfl
    · rw [hm_ex.lbOf_eq_mid]
      exact hnn.trans hm_bds.1
    · have hdh_pos : 0 < dhB.mid := by
        rw [← h.exact_dh.ubOf_eq_mid]; exact lt_of_lt_of_le hd0 h.d_le_dh
      have hdhM : B.cO + 1 ≤ dhB.M := by
        unfold B.mid at hdh_pos
        have hS : (0 : ℝ) < 2 ^ 96 := by positivity
        have hO : ((B.cO : ℕ) : ℝ) = 2 ^ 192 := by unfold B.cO; norm_num
        have h1 : (2 : ℝ) ^ 192 < dhB.M := by
          have := mul_pos hdh_pos hS
          have eq : ((dhB.M : ℝ) - 2 ^ 192) / 2 ^ 96 * 2 ^ 96 = (dhB.M : ℝ) - 2 ^ 192 := by
            field_simp
          linarith
        rw [← hO] at h1
        have hlt : B.cO < dhB.M := by exact_mod_cast h1
        omega
      rw [lbOf_nonneg_iff]
      have hmR : m2.R = 0 := rfl
      have hmM : m2.M = ((B.cO - 1) + dhB.M) / 2 := by
        show Nat.shiftRight (Nat.add (B.cO - 1) dhB.M) 1 = ((B.cO - 1) + dhB.M) / 2
        exact Nat.shiftRight_eq_div_pow _ 1
      rw [hmR, hmM]
      have hcO : 1 ≤ B.cO := by unfold B.cO; omega
      omega

private theorem root_RawDInv {b : BandSpec} (hb : b.Valid) {d : ℝ}
    (hd0 : 0 < d) (hdLo : b.dLoR ≤ d) (hdHi : d ≤ b.dHiR) :
    RawDInv b.dLo.toB.lowerBall b.dHi.toB.upperBall d := by
  have hdLo_mem : Bmem b.dLo.toB b.dLoR := Bmem_RatPair_toB b.dLo
  have hdLo_ok : b.dLo.toB.ok = true := B.ofRat_ok b.dLo.num b.dLo.den
  have hdLo_icc := (Bin_iff_Icc b.dLo.toB b.dLoR).mp (hdLo_mem hdLo_ok)
  have hdHi_mem : Bmem b.dHi.toB b.dHiR := Bmem_RatPair_toB b.dHi
  have hdHi_ok : b.dHi.toB.ok = true := B.ofRat_ok b.dHi.num b.dHi.den
  have hdHi_icc := (Bin_iff_Icc b.dHi.toB b.dHiR).mp (hdHi_mem hdHi_ok)
  have h_dl_cases : (0 ≤ b.dLo.toB.lbOf ∧ b.dLo.toB.R ≤ b.dLo.toB.M) ∨
      b.dLo.toB = ⟨B.cO, 1, true⟩ := by
    have hnn := hb.dLo_nonneg
    unfold BandSpec.dLoR RatPair.toR at hnn
    unfold RatPair.toB B.ofRat
    cases hn : b.dLo.num with
    | ofNat k =>
      dsimp only []
      set q := Nat.div (Nat.shiftLeft k 96) b.dLo.den
      set r := bsel (Nat.beq (Nat.mod (Nat.shiftLeft k 96) b.dLo.den) 0) 0 1
      have hr : r = 0 ∨ r = 1 := by
        unfold r; cases Nat.beq (Nat.mod (Nat.shiftLeft k 96) b.dLo.den) 0 <;> simp [bsel]
      by_cases hq : q = 0
      · rcases hr with hr0 | hr1
        · left
          refine ⟨?_, ?_⟩
          · rw [lbOf_nonneg_iff]; dsimp only [Nat.add_eq]; omega
          · dsimp only [Nat.add_eq]; omega
        · right; rw [hq, hr1]; rfl
      · left
        have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq
        have hr_le : r ≤ 1 := by rcases hr with hr0 | hr1 <;> omega
        refine ⟨?_, ?_⟩
        · rw [lbOf_nonneg_iff]; dsimp only [Nat.add_eq]; omega
        · dsimp only [Nat.add_eq]; omega
    | negSucc k =>
      rw [hn] at hnn
      have hden0 : b.dLo.den = 0 := by
        by_contra hne
        have hden_pos : (0 : ℝ) < (b.dLo.den : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
        have hnum_neg : ((Int.negSucc k : ℤ) : ℝ) < 0 := by
          exact_mod_cast Int.negSucc_lt_zero k
        have hdiv_neg : ((Int.negSucc k : ℤ) : ℝ) / (b.dLo.den : ℝ) < 0 :=
          div_neg_of_neg_of_pos hnum_neg hden_pos
        linarith
      right
      rw [hden0]
      dsimp only []
      have hdiv0 : Nat.div (Nat.shiftLeft (Nat.add k 1) 96) 0 = 0 := Nat.div_zero _
      have hmod0 : Nat.mod (Nat.shiftLeft (Nat.add k 1) 96) 0 = Nat.shiftLeft (Nat.add k 1) 96 :=
        Nat.mod_zero _
      have hsh_ne : Nat.beq (Nat.shiftLeft (Nat.add k 1) 96) 0 = false := by
        cases hb0 : Nat.beq (Nat.shiftLeft (Nat.add k 1) 96) 0
        · rfl
        · exfalso
          have heq := Nat.eq_of_beq_eq_true hb0
          rw [show Nat.shiftLeft (Nat.add k 1) 96 = (Nat.add k 1) * 2 ^ 96 from Nat.shiftLeft_eq _ 96] at heq
          simp only [Nat.add_eq] at heq
          exact (Nat.mul_pos (Nat.succ_pos k) (Nat.pow_pos (by decide : 0 < 2))).ne' heq
      rw [hdiv0, hmod0, hsh_ne, bsel_false]
      have hsub1 : Nat.sub 0 B.cO = 0 := Nat.zero_sub B.cO
      rw [hsub1]
      rfl
  have hex_dl : ExactPt b.dLo.toB.lowerBall := by
    rcases h_dl_cases with ⟨_, hRM⟩ | heq
    · refine ⟨?_, by rw [(B.lowerBall_spec b.dLo.toB).1, hdLo_ok]⟩
      unfold B.lowerBall; dsimp only [Nat.sub_eq]; omega
    · rw [heq]; refine ⟨?_, rfl⟩
      have hcO : 1 ≤ B.cO := by unfold B.cO; omega
      unfold B.lowerBall; dsimp only [Nat.sub_eq]; omega
  have hex_dh : ExactPt b.dHi.toB.upperBall := ⟨rfl, hdHi_ok⟩
  have hdh_ub : b.dHi.toB.ubOf ≤ 1 / 16 := by
    -- `b.dHi.toB` encloses `b.dHiR ≤ 1/20` with radius `≤ 2⁻⁹⁶` (or `b.dHiR > 0` gives `Int.ofNat`).
    have hdHi_pos : 0 < b.dHiR := lt_of_le_of_lt hb.dLo_nonneg hb.dLo_lt_dHi
    have hR_le : b.dHi.toB.R ≤ 1 := by
      unfold BandSpec.dHiR RatPair.toR at hdHi_pos
      unfold RatPair.toB B.ofRat
      cases hn : b.dHi.num with
      | ofNat k =>
        dsimp only []
        cases Nat.beq (Nat.mod (Nat.shiftLeft k 96) b.dHi.den) 0 <;> simp [bsel]
      | negSucc k =>
        exfalso
        rw [hn] at hdHi_pos
        have hnum_neg : ((Int.negSucc k : ℤ) : ℝ) < 0 := by exact_mod_cast Int.negSucc_lt_zero k
        by_cases hden : b.dHi.den = 0
        · simp [hden] at hdHi_pos
        · have hden_pos : (0 : ℝ) < b.dHi.den := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hden)
          linarith [div_neg_of_neg_of_pos hnum_neg hden_pos]
    have hrad_le : b.dHi.toB.rad ≤ 1 / 2 ^ 96 := by
      unfold B.rad
      have hR' : (b.dHi.toB.R : ℝ) ≤ 1 := by exact_mod_cast hR_le
      exact div_le_div_of_nonneg_right hR' (by positivity)
    have hub_le : b.dHi.toB.ubOf ≤ b.dHiR + 2 * b.dHi.toB.rad := by
      unfold B.lbOf B.ubOf at hdHi_icc
      unfold B.ubOf
      linarith [hdHi_icc.1]
    linarith [hb.dHi_le_max]
  refine ⟨hex_dl, hex_dh, ?_, ?_, ?_, ?_⟩
  · rw [(B.lowerBall_spec b.dLo.toB).2.1]
    exact hdLo_icc.1.trans hdLo
  · rw [(B.upperBall_spec b.dHi.toB).2.2]
    exact hdHi.trans hdHi_icc.2
  · rw [(B.upperBall_spec b.dHi.toB).2.2]
    exact hdh_ub
  · rcases h_dl_cases with ⟨hnn, _⟩ | heq
    · left; rwa [(B.lowerBall_spec b.dLo.toB).2.1]
    · right; rw [heq]; rfl

private theorem evalC2Tree_sound_inv {leafFn : B → B → B → B → B → B → Nat → Bool}
    {P : ℝ → ℝ → ℝ → Prop}
    {a0 b0 a1 b1 a2 b2 : B} {t : C2Tree} {u0 u1 d : ℝ} (hd0 : 0 < d)
    (hEval : evalC2Tree leafFn a0 b0 a1 b1 a2 b2 t = true)
    (hEx0 : ExactPt a0 ∧ ExactPt b0) (hEx1 : ExactPt a1 ∧ ExactPt b1)
    (hD : RawDInv a2 b2 d)
    (hBox : Box3 a0 b0 a1 b1 a2 b2 u0 u1 d)
    (hLeaf : ∀ x0 y0 x1 y1 x2 y2 tag,
      ExactPt x0 ∧ ExactPt y0 → ExactPt x1 ∧ ExactPt y1 → RawDInv x2 y2 d →
      leafFn x0 y0 x1 y1 x2 y2 tag = true →
      Box3 x0 y0 x1 y1 x2 y2 u0 u1 d → P u0 u1 d) :
    P u0 u1 d := by
  induction t generalizing a0 b0 a1 b1 a2 b2 with
  | lf tag =>
    exact hLeaf a0 b0 a1 b1 a2 b2 tag hEx0 hEx1 hD hEval hBox
  | spX l r ihL ihR =>
    simp only [evalC2Tree, band_eq_true_iff] at hEval
    rcases B.midPt_split hBox.1.1 hBox.1.2 with hm | hm
    · exact ihL hEval.1 ⟨hEx0.1, hEx0.1.midPt hEx0.2⟩ hEx1 hD ⟨hm, hBox.2⟩
    · exact ihR hEval.2 ⟨hEx0.1.midPt hEx0.2, hEx0.2⟩ hEx1 hD ⟨hm, hBox.2⟩
  | spY l r ihL ihR =>
    simp only [evalC2Tree, band_eq_true_iff] at hEval
    rcases B.midPt_split hBox.2.1.1 hBox.2.1.2 with hm | hm
    · exact ihL hEval.1 hEx0 ⟨hEx1.1, hEx1.1.midPt hEx1.2⟩ hD ⟨hBox.1, hm, hBox.2.2⟩
    · exact ihR hEval.2 hEx0 ⟨hEx1.1.midPt hEx1.2, hEx1.2⟩ hD ⟨hBox.1, hm, hBox.2.2⟩
  | spZ l r ihL ihR =>
    simp only [evalC2Tree, band_eq_true_iff] at hEval
    have hsp := hD.split hd0
    rcases B.midPt_split hBox.2.2.1 hBox.2.2.2 with hm | hm
    · exact ihL hEval.1 hEx0 hEx1 (hsp.1 hm.2) ⟨hBox.1, hBox.2.1, hm⟩
    · exact ihR hEval.2 hEx0 hEx1 (hsp.2 hm.1) ⟨hBox.1, hBox.2.1, hm⟩

/-- Enhanced `C2Cover` soundness propagating `ExactPt` on spatial coordinates and `LeafDBounds`
on the `d`-interval `[b.dLo.toB.lowerBall, b.dHi.toB.upperBall]`. -/
theorem C2Cover_sound_band {b : BandSpec} (hb : b.Valid)
    {leafFn : B → B → B → B → B → B → Nat → Bool}
    {P : ℝ → ℝ → ℝ → Prop}
    {a0 b0 a1 b1 : B} {u0 u1 d : ℝ}
    (hd : 0 < d ∧ b.dLoR ≤ d ∧ d ≤ b.dHiR)
    (hEx0 : ExactPt a0 ∧ ExactPt b0)
    (hEx1 : ExactPt a1 ∧ ExactPt b1)
    (hBox0 : a0.lbOf ≤ u0 ∧ u0 ≤ b0.ubOf)
    (hBox1 : a1.lbOf ≤ u1 ∧ u1 ≤ b1.ubOf)
    (hCov : C2Cover leafFn a0 b0 a1 b1 b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    (hLeaf : ∀ x0 y0 x1 y1 x2 y2 tag,
      ExactPt x0 ∧ ExactPt y0 → ExactPt x1 ∧ ExactPt y1 →
      LeafDBounds x2 y2 d →
      leafFn x0 y0 x1 y1 x2 y2 tag = true →
      Box3 x0 y0 x1 y1 x2 y2 u0 u1 d → P u0 u1 d) :
    P u0 u1 d := by
  have hD0 := root_RawDInv hb hd.1 hd.2.1 hd.2.2
  have hdMax : d ≤ 1 / 20 := hd.2.2.trans hb.dHi_le_max
  suffices ∀ x0 y0 x1 y1 x2 y2,
      C2Cover leafFn x0 y0 x1 y1 x2 y2 →
      ExactPt x0 ∧ ExactPt y0 → ExactPt x1 ∧ ExactPt y1 →
      RawDInv x2 y2 d →
      Box3 x0 y0 x1 y1 x2 y2 u0 u1 d → P u0 u1 d by
    exact this a0 b0 a1 b1 _ _ hCov hEx0 hEx1 hD0 ⟨hBox0, hBox1, hD0.dl_le_d, hD0.d_le_dh⟩
  intro x0 y0 x1 y1 x2 y2 hC
  induction hC with
  | tree t hEval =>
    intro hx0 hx1 hx2 hB
    exact evalC2Tree_sound_inv hd.1 hEval hx0 hx1 hx2 hB fun z0 w0 z1 w1 z2 w2 tag hz0 hz1 hz2 =>
      hLeaf z0 w0 z1 w1 z2 w2 tag hz0 hz1 (hz2.toLeafDBounds hd.1 hdMax)
  | spX _ _ ihL ihR =>
    intro hx0 hx1 hx2 hB
    rcases B.midPt_split hB.1.1 hB.1.2 with hm | hm
    · exact ihL ⟨hx0.1, hx0.1.midPt hx0.2⟩ hx1 hx2 ⟨hm, hB.2⟩
    · exact ihR ⟨hx0.1.midPt hx0.2, hx0.2⟩ hx1 hx2 ⟨hm, hB.2⟩
  | spY _ _ ihL ihR =>
    intro hx0 hx1 hx2 hB
    rcases B.midPt_split hB.2.1.1 hB.2.1.2 with hm | hm
    · exact ihL hx0 ⟨hx1.1, hx1.1.midPt hx1.2⟩ hx2 ⟨hB.1, hm, hB.2.2⟩
    · exact ihR hx0 ⟨hx1.1.midPt hx1.2, hx1.2⟩ hx2 ⟨hB.1, hm, hB.2.2⟩
  | spZ _ _ ihL ihR =>
    intro hx0 hx1 hx2 hB
    have hsp := hx2.split hd.1
    rcases B.midPt_split hB.2.2.1 hB.2.2.2 with hm | hm
    · exact ihL hx0 hx1 (hsp.1 hm.2) ⟨hB.1, hB.2.1, hm⟩
    · exact ihR hx0 hx1 (hsp.2 hm.1) ⟨hB.1, hB.2.1, hm⟩

/-! ## 4. Pure-Concavity Monotonicity of `D_twoPt` -/

/-- Concave fixed-step increment inequality: for `x ≤ y` and `h ≥ 0` in `[0, 1]`,
`G_kern (y + h) - G_kern y ≤ G_kern (x + h) - G_kern x`. -/
theorem G_kern_concave_step {x y h : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hh : 0 ≤ h) (hyh : y + h ≤ 1) :
    G_kern (y + h) - G_kern y ≤ G_kern (x + h) - G_kern x := by
  have hc := G_kern_strictConcaveOn.concaveOn
  by_cases hlen : y + h = x
  · have hy : y = x := by linarith
    have hh0 : h = 0 := by linarith
    simp [hy, hh0]
  · have hL : 0 < y + h - x := sub_pos.mpr (lt_of_le_of_ne (by linarith) (Ne.symm hlen))
    set L := y + h - x
    have ha1 : 0 ≤ (y - x) / L := div_nonneg (by linarith) hL.le
    have hb1 : 0 ≤ h / L := div_nonneg hh hL.le
    have hsum1 : (y - x) / L + h / L = 1 := by
      rw [← add_div, div_eq_iff hL.ne']; ring
    have hsum2 : h / L + (y - x) / L = 1 := by linarith
    have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx, by linarith⟩
    have hyh_mem : y + h ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hyh⟩
    have hpt1 : ((y - x) / L) • x + (h / L) • (y + h) = x + h := by
      simp only [smul_eq_mul]; field_simp [hL.ne']; ring
    have hpt2 : (h / L) • x + ((y - x) / L) • (y + h) = y := by
      simp only [smul_eq_mul]; field_simp [hL.ne']; ring
    have h1 := hc.2 hx_mem hyh_mem ha1 hb1 hsum1
    have h2 := hc.2 hx_mem hyh_mem hb1 ha1 hsum2
    rw [hpt1] at h1
    rw [hpt2] at h2
    simp only [smul_eq_mul] at h1 h2
    have hadd : G_kern (x + h) + G_kern y ≥
        ((y - x) / L + h / L) * G_kern x + (h / L + (y - x) / L) * G_kern (y + h) := by
      linarith
    rw [hsum1, hsum2, one_mul, one_mul] at hadd
    linarith

theorem D_twoPt_anti_left {p0 p0' p1 d : ℝ}
    (hp0 : 0 ≤ p0) (hp : p0 ≤ p0') (hp01 : p0' ≤ p1) (hp1 : p1 ≤ 1)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    D_twoPt p0' p1 d ≤ D_twoPt p0 p1 d := by
  have h1md : 0 ≤ 1 - d := by linarith
  set δ := p0' - p0
  have hδ : 0 ≤ δ := by linarith
  set r := p0 + (1 - d) * δ
  set q0 := p0 + d * (p1 - p0)
  set q1 := p1 - d * (p1 - p0)
  have eq_q0' : q0 + (1 - d) * δ = p0' + d * (p1 - p0') := by ring
  have eq_q1' : q1 + d * δ = p1 - d * (p1 - p0') := by ring
  have eq_p0' : r + d * δ = p0' := by ring
  have hs1 := G_kern_concave_step (x := p0) (y := q0) (h := (1 - d) * δ) hp0
    (by linarith [mul_nonneg hd0 (show 0 ≤ p1 - p0 by linarith)])
    (mul_nonneg h1md hδ)
    (by
      have h_id : q0 + (1 - d) * δ = 1 - (1 - d) * (1 - p0') - d * (1 - p1) := by ring
      linarith [mul_nonneg h1md (show 0 ≤ 1 - p0' by linarith),
        mul_nonneg hd0 (show 0 ≤ 1 - p1 by linarith)])
  have hs2 := G_kern_concave_step (x := r) (y := q1) (h := d * δ)
    (by linarith [mul_nonneg h1md hδ])
    (by
      have h_id : q1 - r = (1 - d) * (p1 - p0') := by ring
      linarith [mul_nonneg h1md (show 0 ≤ p1 - p0' by linarith)])
    (mul_nonneg hd0 hδ)
    (by
      rw [eq_q1']
      linarith [mul_nonneg hd0 (show 0 ≤ p1 - p0' by linarith)])
  rw [eq_q0'] at hs1
  rw [eq_q1', eq_p0'] at hs2
  unfold D_twoPt
  linarith

theorem D_twoPt_mono_right {p0 p1' p1 d : ℝ}
    (hp0 : 0 ≤ p0) (hp01 : p0 ≤ p1') (hp : p1' ≤ p1) (hp1 : p1 ≤ 1)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    D_twoPt p0 p1' d ≤ D_twoPt p0 p1 d := by
  have h1md : 0 ≤ 1 - d := by linarith
  set δ := p1 - p1'
  have hδ : 0 ≤ δ := by linarith
  set s := p1' + d * δ
  set q0' := p0 + d * (p1' - p0)
  set q1' := p1' - d * (p1' - p0)
  have eq_q0 : q0' + d * δ = p0 + d * (p1 - p0) := by ring
  have eq_q1 : q1' + (1 - d) * δ = p1 - d * (p1 - p0) := by ring
  have eq_p1 : s + (1 - d) * δ = p1 := by ring
  have hs1 := G_kern_concave_step (x := q0') (y := p1') (h := d * δ)
    (by linarith [mul_nonneg hd0 (show 0 ≤ p1' - p0 by linarith)])
    (by
      have h_id : p1' - q0' = (1 - d) * (p1' - p0) := by ring
      linarith [mul_nonneg h1md (show 0 ≤ p1' - p0 by linarith)])
    (mul_nonneg hd0 hδ)
    (by
      have h_id : p1' + d * δ = p1 - (1 - d) * δ := by ring
      linarith [mul_nonneg h1md hδ])
  have hs2 := G_kern_concave_step (x := q1') (y := s) (h := (1 - d) * δ)
    (by
      have h_id : q1' = (1 - d) * p1' + d * p0 := by ring
      linarith [mul_nonneg h1md (hp0.trans hp01), mul_nonneg hd0 hp0])
    (by
      have h_id : s - q1' = d * (p1 - p0) := by ring
      linarith [mul_nonneg hd0 (show 0 ≤ p1 - p0 by linarith)])
    (mul_nonneg h1md hδ)
    (by rw [eq_p1]; exact hp1)
  rw [eq_q0] at hs1
  rw [eq_q1, eq_p1] at hs2
  unfold D_twoPt
  linarith

theorem D_twoPt_div_d_anti_one {p0 p1 d dh : ℝ}
    (hp0 : 0 ≤ p0) (hp01 : p0 ≤ p1) (hp1 : p1 ≤ 1)
    (hd0 : 0 < d) (hddh : d ≤ dh) (hdh1 : dh ≤ 1) :
    D_twoPt p0 p1 dh / dh ≤ D_twoPt p0 p1 d / d := by
  have hdh_pos : 0 < dh := lt_of_lt_of_le hd0 hddh
  have h1mdh : 0 ≤ 1 - dh := by linarith
  set lam := d / dh
  have hlam0 : 0 ≤ lam := div_nonneg hd0.le hdh_pos.le
  have hlam1 : 0 ≤ 1 - lam := by
    have : lam ≤ 1 := (div_le_one hdh_pos).mpr hddh
    linarith
  have hc := G_kern_strictConcaveOn.concaveOn
  have hp0_mem : p0 ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0, hp01.trans hp1⟩
  have hp1_mem : p1 ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.trans hp01, hp1⟩
  have hq0_mem : p0 + dh * (p1 - p0) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [mul_nonneg hdh_pos.le (show 0 ≤ p1 - p0 by linarith)],
     by
      have h_id : p0 + dh * (p1 - p0) = 1 - (1 - dh) * (1 - p0) - dh * (1 - p1) := by ring
      linarith [mul_nonneg h1mdh (show 0 ≤ 1 - p0 by linarith),
        mul_nonneg hdh_pos.le (show 0 ≤ 1 - p1 by linarith)]⟩
  have hq1_mem : p1 - dh * (p1 - p0) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by
      have h_id : p1 - dh * (p1 - p0) = (1 - dh) * p1 + dh * p0 := by ring
      linarith [mul_nonneg h1mdh (hp0.trans hp01), mul_nonneg hdh_pos.le hp0],
     by linarith [mul_nonneg hdh_pos.le (show 0 ≤ p1 - p0 by linarith)]⟩
  have h1 := hc.2 hp0_mem hq0_mem hlam1 hlam0 (by ring)
  have h2 := hc.2 hp1_mem hq1_mem hlam1 hlam0 (by ring)
  simp only [smul_eq_mul] at h1 h2
  have eq1 : (1 - lam) * p0 + lam * (p0 + dh * (p1 - p0)) = p0 + d * (p1 - p0) := by
    unfold lam; field_simp [hdh_pos.ne']; ring
  have eq2 : (1 - lam) * p1 + lam * (p1 - dh * (p1 - p0)) = p1 - d * (p1 - p0) := by
    unfold lam; field_simp [hdh_pos.ne']; ring
  rw [eq1] at h1; rw [eq2] at h2
  have hsum : lam * D_twoPt p0 p1 dh ≤ D_twoPt p0 p1 d := by
    unfold D_twoPt; linarith
  rw [div_le_div_iff₀ hdh_pos hd0]
  have hmul := mul_le_mul_of_nonneg_right hsum hdh_pos.le
  have hlam_dh : lam * D_twoPt p0 p1 dh * dh = D_twoPt p0 p1 dh * d := by
    unfold lam; field_simp [hdh_pos.ne']
  linarith

/-! ## 5. Smoothness of `G_kern` on `(0, 1)` & 1D Calculus Lemmas -/

private theorem dummy_Bmem (x : ℝ) : Bmem ⟨0, 0, false⟩ x := fun h => nomatch h

theorem hasDerivAt_G_kern {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt G_kern (deriv G_kern p) p :=
  (GTaylor4_sound (dummy_Bmem p) hp0 hp1).deriv1.self_of_nhds

theorem hasDerivAt_G_d1 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (deriv G_kern) (deriv (deriv G_kern) p) p :=
  (GTaylor4_sound (dummy_Bmem p) hp0 hp1).deriv2.self_of_nhds

theorem hasDerivAt_G_d2 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (deriv^[2] G_kern) (deriv^[3] G_kern p) p :=
  (GTaylor4_sound (dummy_Bmem p) hp0 hp1).deriv3.self_of_nhds

theorem hasDerivAt_G_d3 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (deriv^[3] G_kern) (deriv^[4] G_kern p) p :=
  (GTaylor4_sound (dummy_Bmem p) hp0 hp1).deriv4

theorem Bmem_GJet_d2 {pB : B} {p : ℝ} (hp : Bmem pB p) (hp0 : 0 < p) (hp1 : p < 1) :
    Bmem (GJet pB).2.2 (deriv (deriv G_kern) p) := by
  have hj := GTaylor2_sound hp hp0 hp1
  unfold GJet
  dsimp only []
  have eq : 2 * (deriv (deriv G_kern) p / 2) = deriv (deriv G_kern) p := by ring
  exact eq ▸ Bmem_mul Bmem_two hj.mem2

/-- 1D MVT comparison: if `|f'(x)| ≤ g'(x)` on `(a, b)` with `a ≤ b` and `f, g` continuous on `[a, b]`,
then `|f b - f a| ≤ g b - g a`. -/
theorem abs_sub_le_of_deriv_le_deriv {f f' g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Set.Icc a b)) (hgc : ContinuousOn g (Set.Icc a b))
    (hf : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hg : ∀ x ∈ Set.Ioo a b, HasDerivAt g (g' x) x)
    (hbnd : ∀ x ∈ Set.Ioo a b, |f' x| ≤ g' x) :
    |f b - f a| ≤ g b - g a := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · rw [abs_le]
    constructor
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x => g x + f x)
        (fun x => g' x + f' x) hlt (hgc.add hfc) (fun x hx => (hg x hx).add (hf x hx))
      have hnn : 0 ≤ g' c + f' c := by linarith [(abs_le.mp (hbnd c hc)).1]
      have hba : 0 < b - a := sub_pos.mpr hlt
      have hprod := mul_nonneg hnn hba.le
      rw [hslope, div_mul_cancel₀ _ hba.ne'] at hprod
      linarith
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x => g x - f x)
        (fun x => g' x - f' x) hlt (hgc.sub hfc) (fun x hx => (hg x hx).sub (hf x hx))
      have hnn : 0 ≤ g' c - f' c := by linarith [(abs_le.mp (hbnd c hc)).2]
      have hba : 0 < b - a := sub_pos.mpr hlt
      have hprod := mul_nonneg hnn hba.le
      rw [hslope, div_mul_cancel₀ _ hba.ne'] at hprod
      linarith

/-- Symmetric 1D MVT bound between any two points `x, y ∈ [lo, hi]`. -/
theorem abs_sub_le_of_hasDerivAt_Icc {f f' : ℝ → ℝ} {lo hi x y M : ℝ}
    (hx : lo ≤ x ∧ x ≤ hi) (hy : lo ≤ y ∧ y ≤ hi) (_hM : 0 ≤ M)
    (hderiv : ∀ t, lo ≤ t → t ≤ hi → HasDerivAt f (f' t) t ∧ |f' t| ≤ M) :
    |f y - f x| ≤ M * |y - x| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm (f y) (f x), abs_sub_comm y x]
    exact this hy hx (le_of_not_ge hxy)
  have hcont : ContinuousOn f (Set.Icc x y) := fun t ht =>
    (hderiv t (hx.1.trans ht.1) (ht.2.trans hy.2)).1.continuousAt.continuousWithinAt
  have hgcont : ContinuousOn (fun z : ℝ => M * z) (Set.Icc x y) :=
    continuousOn_const.mul continuousOn_id
  have h1 := abs_sub_le_of_deriv_le_deriv (g := fun z => M * z) (g' := fun _ => M)
    hxy hcont hgcont
    (fun t ht => (hderiv t (hx.1.trans ht.1.le) (ht.2.le.trans hy.2)).1)
    (fun t _ => ((hasDerivAt_id t).const_mul M).congr_deriv (mul_one M))
    (fun t ht => (hderiv t (hx.1.trans ht.1.le) (ht.2.le.trans hy.2)).2)
  rwa [abs_of_nonneg (sub_nonneg.mpr hxy), mul_sub]

/-- Existential wrapper around `abs_sub_le_of_hasDerivAt_Icc` avoiding global `f'` definitions. -/
theorem abs_sub_le_of_exists_hasDerivAt_Icc {f : ℝ → ℝ} {lo hi x y M : ℝ}
    (hx : lo ≤ x ∧ x ≤ hi) (hy : lo ≤ y ∧ y ≤ hi) (hM : 0 ≤ M)
    (hderiv : ∀ t, lo ≤ t → t ≤ hi → ∃ d : ℝ, HasDerivAt f d t ∧ |d| ≤ M) :
    |f y - f x| ≤ M * |y - x| := by
  classical
  let f' : ℝ → ℝ := fun t =>
    if ht : lo ≤ t ∧ t ≤ hi then Classical.choose (hderiv t ht.1 ht.2) else 0
  refine abs_sub_le_of_hasDerivAt_Icc (f' := f') hx hy hM fun t ht1 ht2 => ?_
  have ht : lo ≤ t ∧ t ≤ hi := ⟨ht1, ht2⟩
  simpa only [f', dif_pos ht] using Classical.choose_spec (hderiv t ht1 ht2)

/-- Exact Cauchy-MVT + Lagrange-MVT representation of the scaled symmetric second difference:
`(H(m - c z) + H(m + c z) - H(m - z/2) - H(m + z/2)) / (2 dh z²) = (1 - dh) * (-H''(ξ) / 2)`
for some `ξ ∈ (m - z/2, m + z/2)`, where `c = 1/2 - dh`. -/
theorem symm_diff_eq_deriv2 {H H₁ H₂ : ℝ → ℝ} {a b m z dh : ℝ}
    (hz : 0 < z) (hdh0 : 0 < dh) (hdh1 : dh < 1 / 2)
    (hlo : a ≤ m - z / 2) (hhi : m + z / 2 ≤ b)
    (hH₁ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H (H₁ x) x)
    (hH₂ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H₁ (H₂ x) x) :
    ∃ ξ, a ≤ ξ ∧ ξ ≤ b ∧
      (H (m - (1 / 2 - dh) * z) + H (m + (1 / 2 - dh) * z) - H (m - z / 2) - H (m + z / 2)) /
        (2 * dh * z ^ 2) = (1 - dh) * (-H₂ ξ / 2) := by
  set uLo := (1 / 2 - dh) * z
  set uHi := z / 2
  have huLo_pos : 0 < uLo := mul_pos (by linarith) hz
  have hu_lt : uLo < uHi := by
    have : uHi - uLo = dh * z := by unfold uLo uHi; ring
    linarith [mul_pos hdh0 hz]
  let S : ℝ → ℝ := fun u => -(H (m + u) + H (m - u))
  let S' : ℝ → ℝ := fun u => -(H₁ (m + u) - H₁ (m - u))
  have hS_deriv : ∀ u, 0 ≤ u → u ≤ uHi → HasDerivAt S (S' u) u := by
    intro u hu0 hu1
    have hi_sub : HasDerivAt (fun t => m - t) (-1) u :=
      ((hasDerivAt_const u m).sub (hasDerivAt_id u)).congr_deriv (by ring)
    have h1 : HasDerivAt (fun t => H (m + t)) (H₁ (m + u) * 1) u :=
      (hH₁ (m + u) (by linarith) (by linarith)).comp u ((hasDerivAt_id u).const_add m)
    have h2 : HasDerivAt (fun t => H (m - t)) (H₁ (m - u) * (-1)) u :=
      (hH₁ (m - u) (by linarith) (by linarith)).comp u hi_sub
    exact ((h1.add h2).neg).congr_deriv (by unfold S'; ring)
  have hS_cont : ContinuousOn S (Set.Icc uLo uHi) := fun u hu =>
    (hS_deriv u (huLo_pos.le.trans hu.1) hu.2).continuousAt.continuousWithinAt
  have hg_deriv : ∀ u ∈ Set.Ioo uLo uHi, HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by
    intro u _; exact (hasDerivAt_pow 2 u).congr_deriv (by ring)
  obtain ⟨u0, hu0, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    S S' hu_lt hS_cont (fun u hu => hS_deriv u (huLo_pos.le.trans hu.1.le) hu.2.le)
    (fun t => t ^ 2) (fun t => 2 * t) (continuousOn_pow 2) hg_deriv
  have hu0_pos : 0 < u0 := huLo_pos.trans hu0.1
  have hmu_lt : m - u0 < m + u0 := by linarith
  have hH₁_cont : ContinuousOn H₁ (Set.Icc (m - u0) (m + u0)) := fun x hx =>
    (hH₂ x (by linarith [hx.1, hu0.2]) (by linarith [hx.2, hu0.2])).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope H₁ H₂ hmu_lt hH₁_cont
    (fun x hx => hH₂ x (by linarith [hx.1, hu0.2]) (by linarith [hx.2, hu0.2]))
  refine ⟨ξ, by linarith [hξ.1, hu0.2], by linarith [hξ.2, hu0.2], ?_⟩
  have hdiff_sq : uHi ^ 2 - uLo ^ 2 = dh * (1 - dh) * z ^ 2 := by
    unfold uLo uHi; ring
  have hlen : (m + u0) - (m - u0) = 2 * u0 := by ring
  rw [hlen, eq_div_iff (by positivity : (2 * u0 : ℝ) ≠ 0)] at hslope
  have hS'_eq : S' u0 = -(H₂ ξ * (2 * u0)) := by
    unfold S'; linarith
  have hnum_eq : S uHi - S uLo =
      H (m - (1 / 2 - dh) * z) + H (m + (1 / 2 - dh) * z) - H (m - z / 2) - H (m + z / 2) := by
    unfold S uLo uHi; ring
  rw [hdiff_sq, hnum_eq, hS'_eq] at hratio
  have hu0_ne : (2 * u0 : ℝ) ≠ 0 := by positivity
  have hdz_ne : (2 * dh * z ^ 2 : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff hdz_ne]
  have h1 : dh * (1 - dh) * z ^ 2 * (-H₂ ξ) =
      H (m - (1 / 2 - dh) * z) + H (m + (1 / 2 - dh) * z) - H (m - z / 2) - H (m + z / 2) := by
    apply mul_right_cancel₀ hu0_ne
    linarith
  linarith

/-- Symmetric midpoint-chord remainder:
`|h * (H₁(m + h) + H₁(m - h)) - (H(m + h) - H(m - h))| ≤ (2 / 3) * M * h³`
whenever `|H₃| ≤ M` on `[m - h, m + h]`. -/
theorem symm_chord_rem_bound {H H₁ H₂ H₃ : ℝ → ℝ} {a b m h M : ℝ}
    (hh : 0 ≤ h) (hM : 0 ≤ M)
    (hlo : a ≤ m - h) (hhi : m + h ≤ b)
    (hH₁ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H (H₁ x) x)
    (hH₂ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H₁ (H₂ x) x)
    (hH₃ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H₂ (H₃ x) x ∧ |H₃ x| ≤ M) :
    |h * (H₁ (m + h) + H₁ (m - h)) - (H (m + h) - H (m - h))| ≤ (2 / 3) * M * h ^ 3 := by
  let φ : ℝ → ℝ := fun t => t * (H₁ (m + t) + H₁ (m - t)) - (H (m + t) - H (m - t))
  let φ' : ℝ → ℝ := fun t => t * (H₂ (m + t) - H₂ (m - t))
  have hφ_deriv : ∀ t, 0 ≤ t → t ≤ h → HasDerivAt φ (φ' t) t := by
    intro t ht0 hth
    have hi_sub : HasDerivAt (fun u => m - u) (-1) t :=
      ((hasDerivAt_const t m).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun u => H₁ (m + u)) (H₂ (m + t) * 1) t :=
      (hH₂ (m + t) (by linarith) (by linarith)).comp t ((hasDerivAt_id t).const_add m)
    have hd2 : HasDerivAt (fun u => H₁ (m - u)) (H₂ (m - t) * (-1)) t :=
      (hH₂ (m - t) (by linarith) (by linarith)).comp t hi_sub
    have hd3 : HasDerivAt (fun u => H (m + u)) (H₁ (m + t) * 1) t :=
      (hH₁ (m + t) (by linarith) (by linarith)).comp t ((hasDerivAt_id t).const_add m)
    have hd4 : HasDerivAt (fun u => H (m - u)) (H₁ (m - t) * (-1)) t :=
      (hH₁ (m - t) (by linarith) (by linarith)).comp t hi_sub
    have hmul := (hasDerivAt_id t).mul (hd1.add hd2)
    exact (hmul.sub (hd3.sub hd4)).congr_deriv (by
      simp only [Pi.add_apply, id_eq]; unfold φ'; ring)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 h) := fun t ht =>
    (hφ_deriv t ht.1 ht.2).continuousAt.continuousWithinAt
  let g : ℝ → ℝ := fun t => (2 / 3) * M * t ^ 3
  let g' : ℝ → ℝ := fun t => 2 * M * t ^ 2
  have hg_deriv : ∀ t ∈ Set.Ioo 0 h, HasDerivAt g (g' t) t := by
    intro t _
    exact ((hasDerivAt_pow 3 t).const_mul ((2 / 3) * M)).congr_deriv (by unfold g'; ring)
  have hg_cont : ContinuousOn g (Set.Icc 0 h) :=
    continuousOn_const.mul (continuousOn_pow 3)
  have hbnd : ∀ t ∈ Set.Ioo 0 h, |φ' t| ≤ g' t := by
    intro t ht
    have hmvt := abs_sub_le_of_hasDerivAt_Icc
      (f := H₂) (f' := H₃) (lo := a) (hi := b) (x := m - t) (y := m + t)
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
      hM hH₃
    have hlen : |(m + t) - (m - t)| = 2 * t := by
      rw [show (m + t) - (m - t) = 2 * t by ring, abs_of_pos (by linarith [ht.1])]
    rw [hlen] at hmvt
    unfold φ' g'
    rw [abs_mul, abs_of_pos ht.1]
    calc t * |H₂ (m + t) - H₂ (m - t)|
        ≤ t * (M * (2 * t)) := mul_le_mul_of_nonneg_left hmvt ht.1.le
      _ = 2 * M * t ^ 2 := by ring
  have hres := abs_sub_le_of_deriv_le_deriv hh hφ_cont hg_cont
    (fun t ht => hφ_deriv t ht.1.le ht.2.le) hg_deriv hbnd
  have hφ0 : φ 0 = 0 := by dsimp only [φ]; simp
  have hg0 : g 0 = 0 := by unfold g; ring
  rw [hφ0, hg0, sub_zero, sub_zero] at hres
  exact hres

/-- Integral-free `∂_z F_z` remainder bound:
if `|H₄| ≤ M` on `[a, b]` and `[m - z/2, m + z/2] ⊆ [a, b]` with `z > 0`, `0 < dh < 1/2`, then the
`z`-derivative of `(H(m - c z) + H(m + c z) - H(m - z/2) - H(m + z/2)) / (2 dh z²)` has absolute
value at most `(z / 24) * M`. -/
theorem symm_diff_z_deriv_bound {H H₁ H₂ H₃ H₄ : ℝ → ℝ} {a b m z dh M : ℝ}
    (hz : 0 < z) (hdh0 : 0 < dh) (hdh1 : dh < 1 / 2) (hM : 0 ≤ M)
    (hlo : a ≤ m - z / 2) (hhi : m + z / 2 ≤ b)
    (hH₁ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H (H₁ x) x)
    (hH₂ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H₁ (H₂ x) x)
    (hH₃ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H₂ (H₃ x) x)
    (hH₄ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H₃ (H₄ x) x ∧ |H₄ x| ≤ M) :
    let c := 1 / 2 - dh
    let Fz := fun w =>
      (H (m - c * w) + H (m + c * w) - H (m - w / 2) - H (m + w / 2)) / (2 * dh * w ^ 2)
    ∃ dFz : ℝ, HasDerivAt Fz dFz z ∧ |dFz| ≤ (z / 24) * M := by
  intro c Fz
  set uLo := c * z
  set uHi := z / 2
  have hc_pos : 0 < c := by unfold c; linarith
  have huLo_pos : 0 < uLo := mul_pos hc_pos hz
  have hu_le : uLo ≤ uHi := by
    have : uHi - uLo = dh * z := by unfold uLo uHi c; ring
    linarith [mul_pos hdh0 hz]
  let ψ : ℝ → ℝ := fun u => u * (H₁ (m + u) - H₁ (m - u)) - 2 * (H (m + u) + H (m - u))
  let ψ' : ℝ → ℝ := fun u => u * (H₂ (m + u) + H₂ (m - u)) - (H₁ (m + u) - H₁ (m - u))
  have hψ_deriv : ∀ u, 0 ≤ u → u ≤ uHi → HasDerivAt ψ (ψ' u) u := by
    intro u hu0 hu1
    have hi_sub : HasDerivAt (fun t => m - t) (-1) u :=
      ((hasDerivAt_const u m).sub (hasDerivAt_id u)).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun t => H₁ (m + t)) (H₂ (m + u) * 1) u :=
      (hH₂ (m + u) (by linarith) (by linarith)).comp u ((hasDerivAt_id u).const_add m)
    have hd2 : HasDerivAt (fun t => H₁ (m - t)) (H₂ (m - u) * (-1)) u :=
      (hH₂ (m - u) (by linarith) (by linarith)).comp u hi_sub
    have hd3 : HasDerivAt (fun t => H (m + t)) (H₁ (m + u) * 1) u :=
      (hH₁ (m + u) (by linarith) (by linarith)).comp u ((hasDerivAt_id u).const_add m)
    have hd4 : HasDerivAt (fun t => H (m - t)) (H₁ (m - u) * (-1)) u :=
      (hH₁ (m - u) (by linarith) (by linarith)).comp u hi_sub
    exact (((hasDerivAt_id u).mul (hd1.sub hd2)).sub ((hd3.add hd4).const_mul 2)).congr_deriv
      (by simp only [Pi.sub_apply, id_eq]; unfold ψ'; ring)
  have hψ_cont : ContinuousOn ψ (Set.Icc uLo uHi) := fun u hu =>
    (hψ_deriv u (huLo_pos.le.trans hu.1) hu.2).continuousAt.continuousWithinAt
  let g : ℝ → ℝ := fun u => (1 / 6) * M * u ^ 4
  let g' : ℝ → ℝ := fun u => (2 / 3) * M * u ^ 3
  have hg_deriv : ∀ u ∈ Set.Ioo uLo uHi, HasDerivAt g (g' u) u := by
    intro u _
    exact ((hasDerivAt_pow 4 u).const_mul ((1 / 6) * M)).congr_deriv (by unfold g'; ring)
  have hg_cont : ContinuousOn g (Set.Icc uLo uHi) :=
    continuousOn_const.mul (continuousOn_pow 4)
  have hψ'_bnd : ∀ u ∈ Set.Ioo uLo uHi, |ψ' u| ≤ g' u := by
    intro u hu
    exact symm_chord_rem_bound (huLo_pos.le.trans hu.1.le) hM
      (by linarith [hu.2]) (by linarith [hu.2]) hH₂ hH₃ hH₄
  have hdiff_bnd := abs_sub_le_of_deriv_le_deriv hu_le hψ_cont hg_cont
    (fun u hu => hψ_deriv u (huLo_pos.le.trans hu.1.le) hu.2.le) hg_deriv hψ'_bnd
  -- Compute `HasDerivAt Fz` at `z`.
  set dFz := (ψ uLo - ψ uHi) / (2 * dh * z ^ 3)
  refine ⟨dFz, ?_, ?_⟩
  · have hm_cz : HasDerivAt (fun w => H (m - c * w)) (H₁ (m - c * z) * (-c)) z := by
      have hi : HasDerivAt (fun w => m - c * w) (-c) z :=
        ((hasDerivAt_const z m).sub ((hasDerivAt_id z).const_mul c)).congr_deriv (by ring)
      exact (hH₁ (m - c * z) (by linarith) (by linarith)).comp z hi
    have hp_cz : HasDerivAt (fun w => H (m + c * w)) (H₁ (m + c * z) * c) z := by
      have hi : HasDerivAt (fun w => m + c * w) c z :=
        ((hasDerivAt_const z m).add ((hasDerivAt_id z).const_mul c)).congr_deriv (by ring)
      exact (hH₁ (m + c * z) (by linarith) (by linarith)).comp z hi
    have hm_hz : HasDerivAt (fun w => H (m - w / 2)) (H₁ (m - z / 2) * (-1 / 2)) z := by
      have hi : HasDerivAt (fun w => m - w / 2) (-1 / 2) z :=
        ((hasDerivAt_const z m).sub ((hasDerivAt_id z).div_const 2)).congr_deriv (by ring)
      exact (hH₁ (m - z / 2) hlo (by linarith)).comp z hi
    have hp_hz : HasDerivAt (fun w => H (m + w / 2)) (H₁ (m + z / 2) * (1 / 2)) z := by
      have hi : HasDerivAt (fun w => m + w / 2) (1 / 2) z :=
        ((hasDerivAt_const z m).add ((hasDerivAt_id z).div_const 2)).congr_deriv (by ring)
      exact (hH₁ (m + z / 2) (by linarith) hhi).comp z hi
    have hnum := ((hm_cz.add hp_cz).sub hm_hz).sub hp_hz
    have hden : HasDerivAt (fun w : ℝ => 2 * dh * w ^ 2) (2 * dh * (2 * z)) z :=
      ((hasDerivAt_pow 2 z).const_mul (2 * dh)).congr_deriv (by ring)
    have hden_ne : (2 * dh * z ^ 2 : ℝ) ≠ 0 := by positivity
    exact (hnum.div hden hden_ne).congr_deriv (by
      simp only [Pi.add_apply, Pi.sub_apply]
      unfold dFz ψ uLo uHi
      field_simp [hdh0.ne', hz.ne']
      ring)
  · unfold dFz
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * dh * z ^ 3), abs_sub_comm]
    have hpoly : g uHi - g uLo ≤ (1 / 12) * M * dh * z ^ 4 := by
      unfold g uHi uLo c
      have hdh_id : (z / 2) ^ 4 - ((1 / 2 - dh) * z) ^ 4 =
          z ^ 4 * (dh / 2 - dh ^ 2 * ((dh - 1) ^ 2 + 1 / 2)) := by ring
      have hnn : 0 ≤ dh ^ 2 * ((dh - 1) ^ 2 + 1 / 2) := by positivity
      have hle4 : (z / 2) ^ 4 - ((1 / 2 - dh) * z) ^ 4 ≤ z ^ 4 * (dh / 2) := by
        rw [hdh_id]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have eq : (1 / 6) * M * (z / 2) ^ 4 - (1 / 6) * M * ((1 / 2 - dh) * z) ^ 4 =
          (1 / 6) * M * ((z / 2) ^ 4 - ((1 / 2 - dh) * z) ^ 4) := by ring
      rw [eq]
      have := mul_le_mul_of_nonneg_left hle4 (show 0 ≤ (1 / 6) * M by positivity)
      linarith
    have h1 : |ψ uHi - ψ uLo| ≤ (1 / 12) * M * dh * z ^ 4 := hdiff_bnd.trans hpoly
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * dh * z ^ 3)]
    linarith [show (z / 24) * M * (2 * dh * z ^ 3) = (1 / 12) * M * dh * z ^ 4 by ring]

end YuHalf.Check2


theorem solution :
    (∀ (a : B), Bmem a a.mid) ∧
    (Bmem fourL (4 * cL_real)) ∧
    (∀ {c : Bool} {t e : B} {x : ℝ} (ht : Bmem t x) (he : Bmem e x), Bmem (bsel c t e) x) ∧
    (∀ {a : B} (h : B.pos a = true), a.ok = true) ∧
    (∀ {a b : B} (h : B.lt a b = true), a.ok = true ∧ b.ok = true) ∧
    (∀ (m r : ℕ) (k : Bool), (B.mk m r k).ok = k) ∧
    (∀ (lo hi : ℕ) (k : Bool), B.fromNonnegBounds lo hi k =
      B.mk (Nat.add B.cO (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1))
        (B.natMax
          (Nat.sub (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1) lo)
          (Nat.sub hi (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1)))
        k) ∧
    (∀ (lo hi : ℕ) (k : Bool), (B.fromNonnegBounds lo hi k).ok = k) ∧
    (∀ (c : Bool) (x y : B) (k : Bool) (hx : x.ok = k) (hy : y.ok = k), (bsel c x y).ok = k) ∧
    (∀ (a b : B) (k : Bool), B.mulNonnegR a b k =
      bsel (bor (Nat.beq (B.hiNat a) 0) (Nat.beq (B.hiNat b) 0))
        ⟨B.cO, 0, k⟩
        (B.fromNonnegBounds
          (Nat.shiftRight (Nat.mul (B.loNat a) (B.loNat b)) 96)
          (Nat.add (Nat.shiftRight (Nat.mul (B.hiNat a) (B.hiNat b)) 96) 1)
          k)) ∧
    (∀ {a b : B} (h : (B.add a b).ok = true), a.ok = true ∧ b.ok = true) ∧
    (∀ {a b : B} (h : (B.sub a b).ok = true), a.ok = true ∧ b.ok = true) ∧
    (∀ {a b : B} (h : (B.mul a b).ok = true), a.ok = true ∧ b.ok = true) ∧
    (∀ {a b : B} (h : (B.div a b).ok = true), a.ok = true ∧ b.ok = true) ∧
    (∀ {a b : B} (h : (B.hull a b).ok = true), a.ok = true ∧ b.ok = true) ∧
    (∀ {a : B} (h : a.absMax.ok = true), a.ok = true) ∧
    (∀ {a : B} (h : a.lowerBall.ok = true), a.ok = true) ∧
    (∀ {a : B} (h : a.upperBall.ok = true), a.ok = true) ∧
    (∀ {pLo pHi : B} (hok : (GDerivSafe pLo pHi).ok = true), pHi.ubOf < 1) ∧
    (∀ (a : B), 0 ≤ a.lbOf ↔ B.cO + a.R ≤ a.M) ∧
    (∀ {a b : B} (ha : 0 ≤ a.lbOf) (hb : 0 ≤ b.lbOf), 0 ≤ (B.add a b).lbOf) ∧
    (∀ {a b : B} (ha : 0 ≤ a.lbOf) (hb : 0 ≤ b.lbOf), 0 ≤ (B.mul a b).lbOf) ∧
    (∀ {a : B} (h : ExactPt a), a.lbOf = a.mid) ∧
    (∀ {a : B} (h : ExactPt a), a.ubOf = a.mid) ∧
    (∀ {a : B} (h : ExactPt a), a.lbOf = a.ubOf) ∧
    (∀ {a b : B} {u : ℝ} (ha : ExactPt a) (hb : ExactPt b)
    (hlo : a.lbOf ≤ u) (hhi : u ≤ b.ubOf), a.lbOf ≤ (B.midPt a b).mid ∧ (B.midPt a b).mid ≤ b.ubOf) ∧
    (∀ {b : BandSpec} (hb : b.Valid)
    {leafFn : B → B → B → B → B → B → Nat → Bool}
    {P : ℝ → ℝ → ℝ → Prop}
    {a0 b0 a1 b1 : B} {u0 u1 d : ℝ}
    (hd : 0 < d ∧ b.dLoR ≤ d ∧ d ≤ b.dHiR)
    (hEx0 : ExactPt a0 ∧ ExactPt b0)
    (hEx1 : ExactPt a1 ∧ ExactPt b1)
    (hBox0 : a0.lbOf ≤ u0 ∧ u0 ≤ b0.ubOf)
    (hBox1 : a1.lbOf ≤ u1 ∧ u1 ≤ b1.ubOf)
    (hCov : C2Cover leafFn a0 b0 a1 b1 b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    (hLeaf : ∀ x0 y0 x1 y1 x2 y2 tag,
      ExactPt x0 ∧ ExactPt y0 → ExactPt x1 ∧ ExactPt y1 →
      LeafDBounds x2 y2 d →
      leafFn x0 y0 x1 y1 x2 y2 tag = true →
      Box3 x0 y0 x1 y1 x2 y2 u0 u1 d → P u0 u1 d), P u0 u1 d) ∧
    (∀ {p0 p0' p1 d : ℝ}
    (hp0 : 0 ≤ p0) (hp : p0 ≤ p0') (hp01 : p0' ≤ p1) (hp1 : p1 ≤ 1)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1), D_twoPt p0' p1 d ≤ D_twoPt p0 p1 d) ∧
    (∀ {p0 p1' p1 d : ℝ}
    (hp0 : 0 ≤ p0) (hp01 : p0 ≤ p1') (hp : p1' ≤ p1) (hp1 : p1 ≤ 1)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1), D_twoPt p0 p1' d ≤ D_twoPt p0 p1 d) ∧
    (∀ {p0 p1 d dh : ℝ}
    (hp0 : 0 ≤ p0) (hp01 : p0 ≤ p1) (hp1 : p1 ≤ 1)
    (hd0 : 0 < d) (hddh : d ≤ dh) (hdh1 : dh ≤ 1), D_twoPt p0 p1 dh / dh ≤ D_twoPt p0 p1 d / d) ∧
    (∀ {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1), HasDerivAt G_kern (deriv G_kern p) p) ∧
    (∀ {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1), HasDerivAt (deriv G_kern) (deriv (deriv G_kern) p) p) ∧
    (∀ {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1), HasDerivAt (deriv^[2] G_kern) (deriv^[3] G_kern p) p) ∧
    (∀ {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1), HasDerivAt (deriv^[3] G_kern) (deriv^[4] G_kern p) p) ∧
    (∀ {pB : B} {p : ℝ} (hp : Bmem pB p) (hp0 : 0 < p) (hp1 : p < 1), Bmem (GJet pB).2.2 (deriv (deriv G_kern) p)) ∧
    (∀ {f : ℝ → ℝ} {lo hi x y M : ℝ}
    (hx : lo ≤ x ∧ x ≤ hi) (hy : lo ≤ y ∧ y ≤ hi) (hM : 0 ≤ M)
    (hderiv : ∀ t, lo ≤ t → t ≤ hi → ∃ d : ℝ, HasDerivAt f d t ∧ |d| ≤ M), |f y - f x| ≤ M * |y - x|) ∧
    (∀ {H H₁ H₂ : ℝ → ℝ} {a b m z dh : ℝ}
    (hz : 0 < z) (hdh0 : 0 < dh) (hdh1 : dh < 1 / 2)
    (hlo : a ≤ m - z / 2) (hhi : m + z / 2 ≤ b)
    (hH₁ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H (H₁ x) x)
    (hH₂ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H₁ (H₂ x) x), ∃ ξ, a ≤ ξ ∧ ξ ≤ b ∧
      (H (m - (1 / 2 - dh) * z) + H (m + (1 / 2 - dh) * z) - H (m - z / 2) - H (m + z / 2)) /
        (2 * dh * z ^ 2) = (1 - dh) * (-H₂ ξ / 2)) ∧
    (∀ {H H₁ H₂ H₃ : ℝ → ℝ} {a b m h M : ℝ}
    (hh : 0 ≤ h) (hM : 0 ≤ M)
    (hlo : a ≤ m - h) (hhi : m + h ≤ b)
    (hH₁ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H (H₁ x) x)
    (hH₂ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H₁ (H₂ x) x)
    (hH₃ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H₂ (H₃ x) x ∧ |H₃ x| ≤ M), |h * (H₁ (m + h) + H₁ (m - h)) - (H (m + h) - H (m - h))| ≤ (2 / 3) * M * h ^ 3) ∧
    (∀ {H H₁ H₂ H₃ H₄ : ℝ → ℝ} {a b m z dh M : ℝ}
    (hz : 0 < z) (hdh0 : 0 < dh) (hdh1 : dh < 1 / 2) (hM : 0 ≤ M)
    (hlo : a ≤ m - z / 2) (hhi : m + z / 2 ≤ b)
    (hH₁ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H (H₁ x) x)
    (hH₂ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H₁ (H₂ x) x)
    (hH₃ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H₂ (H₃ x) x)
    (hH₄ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H₃ (H₄ x) x ∧ |H₄ x| ≤ M), let c := 1 / 2 - dh
    let Fz := fun w =>
      (H (m - c * w) + H (m + c * w) - H (m - w / 2) - H (m + w / 2)) / (2 * dh * w ^ 2)
    ∃ dFz : ℝ, HasDerivAt Fz dFz z ∧ |dFz| ≤ (z / 24) * M) := ⟨@YuHalf.Check2.Bmem_mid, @YuHalf.Check2.Bmem_fourL, @YuHalf.Check2.Bmem_bsel, @YuHalf.Check2.B.pos_ok, @YuHalf.Check2.B.lt_ok, @YuHalf.Check2.mk_ok_eq, @YuHalf.Check2.fromNonnegBounds_eq_mk, @YuHalf.Check2.fromNonnegBounds_ok_eq, @YuHalf.Check2.bsel_ok_same, @YuHalf.Check2.mulNonnegR_eq_bsel, @YuHalf.Check2.B.add_ok, @YuHalf.Check2.B.sub_ok, @YuHalf.Check2.B.mul_ok, @YuHalf.Check2.B.div_ok, @YuHalf.Check2.B.hull_ok, @YuHalf.Check2.B.absMax_ok, @YuHalf.Check2.B.lowerBall_ok, @YuHalf.Check2.B.upperBall_ok, @YuHalf.Check2.ubOf_lt_one_of_GDerivSafe_ok, @YuHalf.Check2.lbOf_nonneg_iff, @YuHalf.Check2.lbOf_add_nonneg, @YuHalf.Check2.lbOf_mul_nonneg, @YuHalf.Check2.ExactPt.lbOf_eq_mid, @YuHalf.Check2.ExactPt.ubOf_eq_mid, @YuHalf.Check2.ExactPt.lbOf_eq_ubOf, @YuHalf.Check2.ExactPt.midPt_bounds, @YuHalf.Check2.C2Cover_sound_band, @YuHalf.Check2.D_twoPt_anti_left, @YuHalf.Check2.D_twoPt_mono_right, @YuHalf.Check2.D_twoPt_div_d_anti_one, @YuHalf.Check2.hasDerivAt_G_kern, @YuHalf.Check2.hasDerivAt_G_d1, @YuHalf.Check2.hasDerivAt_G_d2, @YuHalf.Check2.hasDerivAt_G_d3, @YuHalf.Check2.Bmem_GJet_d2, @YuHalf.Check2.abs_sub_le_of_exists_hasDerivAt_Icc, @YuHalf.Check2.symm_diff_eq_deriv2, @YuHalf.Check2.symm_chord_rem_bound, @YuHalf.Check2.symm_diff_z_deriv_bound⟩
