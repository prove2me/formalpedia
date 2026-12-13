-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B5_P01_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:46:02.475716+00:00
-- url     : https://prove2.me/submissions/475af076-5e19-4391-b4b9-0da3220fcb3d

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Split the upstream replay at complete witness trees. Imports use registered Prove2Me modules.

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
import Definitions.hex_35.hex_95.Def_YuHalf_Cert_Data_C4_B5_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast

private theorem c4_B5_sub_29_p0 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 36813702 53444748) (.lf 36813702 53444748)) (.spC (.lf 36384804 52658436) (.lf 36384804 52658436))) (.spC (.spC (.lf 36085046 51987160) (.lf 36085046 51987160)) (.spC (.lf 35821651 51390133) (.lf 35821651 51390133)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_29_p1 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 35579617 50871512) (.lf 35579617 50871512)) (.spC (.lf 35406228 50455376) (.lf 35406228 50455376))) (.spC (.spC (.lf 35234184 50007862) (.lf 35234184 50007862)) (.spC (.lf 35096819 49698790) (.lf 35096819 49698790)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_29_p2 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 34967216 49370778) (.lf 34967216 49370778)) (.spC (.lf 34864873 49063749) (.lf 34864873 49063749))) (.spC (.spC (.lf 34796976 48825945) (.lf 34796976 48825945)) (.spC (.lf 34729080 48605281) (.lf 34729080 48605281)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_29_p3 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 34695429 48419655) (.lf 34695429 48419655)) (.spC (.lf 34627730 48216560) (.spC (.lf 34644639 48182743) (.lf 34644639 48182743)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_29_p4 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 34627730 48098236) (.lf 34627730 48098236)) (.spC (.lf 34610822 48013696) (.lf 34610822 48013696))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_29_p5 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 34593947 47946162) (.spT (.lf 36496477 36496477) (.lf 34593947 47929271))) (.spC (.spT (.lf 36472656 36472656) (.lf 34593947 47895488)) (.spT (.lf 36449604 36449604) (.lf 34593947 47861704)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_29 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 36813702 53444748) (.lf 36813702 53444748)) (.spC (.lf 36384804 52658436) (.lf 36384804 52658436))) (.spC (.spC (.lf 36085046 51987160) (.lf 36085046 51987160)) (.spC (.lf 35821651 51390133) (.lf 35821651 51390133)))) (.spC (.spC (.spC (.lf 35579617 50871512) (.lf 35579617 50871512)) (.spC (.lf 35406228 50455376) (.lf 35406228 50455376))) (.spC (.spC (.lf 35234184 50007862) (.lf 35234184 50007862)) (.spC (.lf 35096819 49698790) (.lf 35096819 49698790))))) (.spC (.spC (.spC (.spC (.lf 34967216 49370778) (.lf 34967216 49370778)) (.spC (.lf 34864873 49063749) (.lf 34864873 49063749))) (.spC (.spC (.lf 34796976 48825945) (.lf 34796976 48825945)) (.spC (.lf 34729080 48605281) (.lf 34729080 48605281)))) (.spC (.spC (.spC (.lf 34695429 48419655) (.lf 34695429 48419655)) (.spC (.lf 34627730 48216560) (.spC (.lf 34644639 48182743) (.lf 34644639 48182743)))) (.spC (.spC (.spC (.lf 34627730 48098236) (.lf 34627730 48098236)) (.spC (.lf 34610822 48013696) (.lf 34610822 48013696))) (.spC (.spC (.lf 34593947 47946162) (.spT (.lf 36496477 36496477) (.lf 34593947 47929271))) (.spC (.spT (.lf 36472656 36472656) (.lf 34593947 47895488)) (.spT (.lf 36449604 36449604) (.lf 34593947 47861704)))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) c4_B5_sub_29_p0 c4_B5_sub_29_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) c4_B5_sub_29_p2 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) c4_B5_sub_29_p3 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩) (by decide +kernel) c4_B5_sub_29_p4 c4_B5_sub_29_p5))))

private theorem c4_B5_sub_30_p0 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 61015659 88976081) (.lf 61015659 88976081)) (.spC (.lf 60837077 88440334) (.lf 60837077 88440334))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_30_p1 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 60777781 87905689) (.spT (.lf 65078442 65078442) (.lf 60748104 87816659))) (.spC (.spT (.lf 64941016 64941016) (.lf 60718486 87609212)) (.spT (.lf 64817075 64817075) (.lf 60718486 87431326)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_30_p2 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64705546 64705546) (.lf 60689070 87254191)) (.spT (.lf 64605463 64605463) (.lf 60689070 87076391))) (.spC (.spT (.lf 64515955 64515955) (.lf 60718703 86957886)) (.spT (.lf 64436232 64436232) (.lf 60718703 86809647)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_30_p3 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64365580 64365580) (.lf 60748336 86720790)) (.spT (.lf 64303349 64303349) (.lf 60777998 86602141))) (.spC (.spT (.lf 64248946 64248946) (.lf 60807690 86513111)) (.spT (.lf 64201831 64201831) (.lf 60837381 86424037)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_30_p4 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64161510 64161510) (.lf 60864613 86334723)) (.spT (.lf 52237639 73900052) (.lf 60924080 86275256))) (.spC (.spT (.lf 52263133 73834487) (.lf 60953813 86215730)) (.spT (.lf 52195054 73762801) (.lf 61013397 86156147)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_30_p5 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52245989 73691123) (.lf 61072937 86096564)) (.spT (.lf 52297035 73649167) (.lf 61132607 86066728))) (.spC (.spT (.lf 52348119 73607203) (.lf 61192322 86036893)) (.spT (.lf 52399240 73565185) (.lf 61252080 86007014)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_30_p6 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52450626 73522621) (.lf 61312148 85976651)) (.spT (.lf 52501873 73480501) (.lf 61372052 85946699))) (.spC (.spT (.lf 52338719 73462205) (.lf 61461982 85946670)) (.spT (.lf 52389856 73419981) (.lf 61522033 85916644)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_30_p7 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52440931 73407681) (.lf 61582011 85916527)) (.spT (.lf 52517786 73389348) (.lf 61672263 85916527))) (.spC (.spT (.lf 52569174 73377091) (.lf 61732607 85916527)) (.spT (.lf 52646254 73358705) (.lf 61823124 85916527)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_30 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 61015659 88976081) (.lf 61015659 88976081)) (.spC (.lf 60837077 88440334) (.lf 60837077 88440334))) (.spC (.spC (.lf 60777781 87905689) (.spT (.lf 65078442 65078442) (.lf 60748104 87816659))) (.spC (.spT (.lf 64941016 64941016) (.lf 60718486 87609212)) (.spT (.lf 64817075 64817075) (.lf 60718486 87431326))))) (.spC (.spC (.spC (.spT (.lf 64705546 64705546) (.lf 60689070 87254191)) (.spT (.lf 64605463 64605463) (.lf 60689070 87076391))) (.spC (.spT (.lf 64515955 64515955) (.lf 60718703 86957886)) (.spT (.lf 64436232 64436232) (.lf 60718703 86809647)))) (.spC (.spC (.spT (.lf 64365580 64365580) (.lf 60748336 86720790)) (.spT (.lf 64303349 64303349) (.lf 60777998 86602141))) (.spC (.spT (.lf 64248946 64248946) (.lf 60807690 86513111)) (.spT (.lf 64201831 64201831) (.lf 60837381 86424037)))))) (.spC (.spC (.spC (.spC (.spT (.lf 64161510 64161510) (.lf 60864613 86334723)) (.spT (.lf 52237639 73900052) (.lf 60924080 86275256))) (.spC (.spT (.lf 52263133 73834487) (.lf 60953813 86215730)) (.spT (.lf 52195054 73762801) (.lf 61013397 86156147)))) (.spC (.spC (.spT (.lf 52245989 73691123) (.lf 61072937 86096564)) (.spT (.lf 52297035 73649167) (.lf 61132607 86066728))) (.spC (.spT (.lf 52348119 73607203) (.lf 61192322 86036893)) (.spT (.lf 52399240 73565185) (.lf 61252080 86007014))))) (.spC (.spC (.spC (.spT (.lf 52450626 73522621) (.lf 61312148 85976651)) (.spT (.lf 52501873 73480501) (.lf 61372052 85946699))) (.spC (.spT (.lf 52338719 73462205) (.lf 61461982 85946670)) (.spT (.lf 52389856 73419981) (.lf 61522033 85916644)))) (.spC (.spC (.spT (.lf 52440931 73407681) (.lf 61582011 85916527)) (.spT (.lf 52517786 73389348) (.lf 61672263 85916527))) (.spC (.spT (.lf 52569174 73377091) (.lf 61732607 85916527)) (.spT (.lf 52646254 73358705) (.lf 61823124 85916527))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) c4_B5_sub_30_p0 c4_B5_sub_30_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) c4_B5_sub_30_p2 c4_B5_sub_30_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) c4_B5_sub_30_p4 c4_B5_sub_30_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) c4_B5_sub_30_p6 c4_B5_sub_30_p7)))

private theorem c4_B5_sub_31_p0 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 92953533 136762336) (.lf 109156443 160640308)) (.spT (.lf 93226391 136425228) (.lf 109476863 160373291))) (.spC (.spT (.lf 93545527 136235813) (.lf 109851628 160265857)) (.spT (.lf 93865732 136099842) (.lf 110227648 160212140)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_31_p1 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 94186490 135799894) (.lf 110604318 160210613)) (.spT (.lf 94121387 135541595) (.lf 111037212 160264724))) (.spC (.spT (.lf 94489771 135553478) (.lf 111471803 160373372)) (.spT (.lf 94859594 135619944) (.lf 111908092 160536980)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_31_p2 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 95274979 135611916) (.lf 112398131 160638062)) (.spT (.lf 95694487 135721679) (.lf 112893035 160858019))) (.spC (.spT (.lf 96069211 136010222) (.lf 113335106 161023634)) (.spT (.lf 96269678 136010330) (.lf 113833891 161356158)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_31_p3 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 96693741 136345382) (.lf 114335324 161579546)) (.spT (.lf 97072190 136470367) (.lf 114782821 161803294))) (.spC (.spT (.lf 97499918 136639498) (.lf 115288586 162084049)) (.spT (.lf 97750648 136797031) (.lf 115852620 162366066)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_31 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 92953533 136762336) (.lf 109156443 160640308)) (.spT (.lf 93226391 136425228) (.lf 109476863 160373291))) (.spC (.spT (.lf 93545527 136235813) (.lf 109851628 160265857)) (.spT (.lf 93865732 136099842) (.lf 110227648 160212140)))) (.spC (.spC (.spT (.lf 94186490 135799894) (.lf 110604318 160210613)) (.spT (.lf 94121387 135541595) (.lf 111037212 160264724))) (.spC (.spT (.lf 94489771 135553478) (.lf 111471803 160373372)) (.spT (.lf 94859594 135619944) (.lf 111908092 160536980))))) (.spC (.spC (.spC (.spT (.lf 95274979 135611916) (.lf 112398131 160638062)) (.spT (.lf 95694487 135721679) (.lf 112893035 160858019))) (.spC (.spT (.lf 96069211 136010222) (.lf 113335106 161023634)) (.spT (.lf 96269678 136010330) (.lf 113833891 161356158)))) (.spC (.spC (.spT (.lf 96693741 136345382) (.lf 114335324 161579546)) (.spT (.lf 97072190 136470367) (.lf 114782821 161803294))) (.spC (.spT (.lf 97499918 136639498) (.lf 115288586 162084049)) (.spT (.lf 97750648 136797031) (.lf 115852620 162366066)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) c4_B5_sub_31_p0 c4_B5_sub_31_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) c4_B5_sub_31_p2 c4_B5_sub_31_p3))

private theorem c4_B5_sub_32_p0 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 172875127 257079670) (.lf 204889039 305900887)) (.spT (.lf 174912948 257711772) (.lf 207304234 307108484))) (.spC (.spT (.lf 176974932 258552636) (.lf 209748068 308531667)) (.spT (.lf 179061081 259820261) (.lf 212220540 309973943)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_32_p1 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 180753751 260887697) (.lf 214723713 311632950)) (.spT (.lf 182460117 262401263) (.lf 217254838 313320366))) (.spC (.spT (.lf 184683180 263609547) (.lf 219391620 315029458)) (.spT (.lf 186426642 264727518) (.lf 221977769 316753557)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_32 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 172875127 257079670) (.lf 204889039 305900887)) (.spT (.lf 174912948 257711772) (.lf 207304234 307108484))) (.spC (.spT (.lf 176974932 258552636) (.lf 209748068 308531667)) (.spT (.lf 179061081 259820261) (.lf 212220540 309973943)))) (.spC (.spC (.spT (.lf 180753751 260887697) (.lf 214723713 311632950)) (.spT (.lf 182460117 262401263) (.lf 217254838 313320366))) (.spC (.spT (.lf 184683180 263609547) (.lf 219391620 315029458)) (.spT (.lf 186426642 264727518) (.lf 221977769 316753557))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) c4_B5_sub_32_p0 c4_B5_sub_32_p1)

private theorem c4_B5_sub_33_p0 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 332701192 506253503) (.lf 332701192 506253503)) (.lf 394312524 606371917)) (.spT (.lf 341133100 511286111) (.lf 405243961 614180086))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_33_p1 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.lf 350620238 518087085) (.lf 416514064 622215601)) (.spT (.lf 358102546 524681934) (.lf 426391868 630447104))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_33 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 332701192 506253503) (.lf 332701192 506253503)) (.lf 394312524 606371917)) (.spT (.lf 341133100 511286111) (.lf 405243961 614180086))) (.spC (.spT (.lf 350620238 518087085) (.lf 416514064 622215601)) (.spT (.lf 358102546 524681934) (.lf 426391868 630447104)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) c4_B5_sub_33_p0 c4_B5_sub_33_p1)

theorem c4_B5_sub_34 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 644962223 1027728959) (.lf 644962223 1027728959)) (.lf 762634315 1242219860)) (.spT (.spC (.lf 678359777 1053008928) (.lf 678359777 1053008928)) (.lf 803981958 1272847744))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_35 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1236734045 2144001959) (.lf 1236734045 2144001959)) (.spC (.lf 1643331539 3064493508) (.lf 1643331539 3064493508))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_bot_s0_4 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 32)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 36813702 53444748) (.lf 36813702 53444748)) (.spC (.lf 36384804 52658436) (.lf 36384804 52658436))) (.spC (.spC (.lf 36085046 51987160) (.lf 36085046 51987160)) (.spC (.lf 35821651 51390133) (.lf 35821651 51390133)))) (.spC (.spC (.spC (.lf 35579617 50871512) (.lf 35579617 50871512)) (.spC (.lf 35406228 50455376) (.lf 35406228 50455376))) (.spC (.spC (.lf 35234184 50007862) (.lf 35234184 50007862)) (.spC (.lf 35096819 49698790) (.lf 35096819 49698790))))) (.spC (.spC (.spC (.spC (.lf 34967216 49370778) (.lf 34967216 49370778)) (.spC (.lf 34864873 49063749) (.lf 34864873 49063749))) (.spC (.spC (.lf 34796976 48825945) (.lf 34796976 48825945)) (.spC (.lf 34729080 48605281) (.lf 34729080 48605281)))) (.spC (.spC (.spC (.lf 34695429 48419655) (.lf 34695429 48419655)) (.spC (.lf 34627730 48216560) (.spC (.lf 34644639 48182743) (.lf 34644639 48182743)))) (.spC (.spC (.spC (.lf 34627730 48098236) (.lf 34627730 48098236)) (.spC (.lf 34610822 48013696) (.lf 34610822 48013696))) (.spC (.spC (.lf 34593947 47946162) (.spT (.lf 36496477 36496477) (.lf 34593947 47929271))) (.spC (.spT (.lf 36472656 36472656) (.lf 34593947 47895488)) (.spT (.lf 36449604 36449604) (.lf 34593947 47861704)))))))) = true) ∧
    (evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 61015659 88976081) (.lf 61015659 88976081)) (.spC (.lf 60837077 88440334) (.lf 60837077 88440334))) (.spC (.spC (.lf 60777781 87905689) (.spT (.lf 65078442 65078442) (.lf 60748104 87816659))) (.spC (.spT (.lf 64941016 64941016) (.lf 60718486 87609212)) (.spT (.lf 64817075 64817075) (.lf 60718486 87431326))))) (.spC (.spC (.spC (.spT (.lf 64705546 64705546) (.lf 60689070 87254191)) (.spT (.lf 64605463 64605463) (.lf 60689070 87076391))) (.spC (.spT (.lf 64515955 64515955) (.lf 60718703 86957886)) (.spT (.lf 64436232 64436232) (.lf 60718703 86809647)))) (.spC (.spC (.spT (.lf 64365580 64365580) (.lf 60748336 86720790)) (.spT (.lf 64303349 64303349) (.lf 60777998 86602141))) (.spC (.spT (.lf 64248946 64248946) (.lf 60807690 86513111)) (.spT (.lf 64201831 64201831) (.lf 60837381 86424037)))))) (.spC (.spC (.spC (.spC (.spT (.lf 64161510 64161510) (.lf 60864613 86334723)) (.spT (.lf 52237639 73900052) (.lf 60924080 86275256))) (.spC (.spT (.lf 52263133 73834487) (.lf 60953813 86215730)) (.spT (.lf 52195054 73762801) (.lf 61013397 86156147)))) (.spC (.spC (.spT (.lf 52245989 73691123) (.lf 61072937 86096564)) (.spT (.lf 52297035 73649167) (.lf 61132607 86066728))) (.spC (.spT (.lf 52348119 73607203) (.lf 61192322 86036893)) (.spT (.lf 52399240 73565185) (.lf 61252080 86007014))))) (.spC (.spC (.spC (.spT (.lf 52450626 73522621) (.lf 61312148 85976651)) (.spT (.lf 52501873 73480501) (.lf 61372052 85946699))) (.spC (.spT (.lf 52338719 73462205) (.lf 61461982 85946670)) (.spT (.lf 52389856 73419981) (.lf 61522033 85916644)))) (.spC (.spC (.spT (.lf 52440931 73407681) (.lf 61582011 85916527)) (.spT (.lf 52517786 73389348) (.lf 61672263 85916527))) (.spC (.spT (.lf 52569174 73377091) (.lf 61732607 85916527)) (.spT (.lf 52646254 73358705) (.lf 61823124 85916527))))))) = true) ∧
    (evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 92953533 136762336) (.lf 109156443 160640308)) (.spT (.lf 93226391 136425228) (.lf 109476863 160373291))) (.spC (.spT (.lf 93545527 136235813) (.lf 109851628 160265857)) (.spT (.lf 93865732 136099842) (.lf 110227648 160212140)))) (.spC (.spC (.spT (.lf 94186490 135799894) (.lf 110604318 160210613)) (.spT (.lf 94121387 135541595) (.lf 111037212 160264724))) (.spC (.spT (.lf 94489771 135553478) (.lf 111471803 160373372)) (.spT (.lf 94859594 135619944) (.lf 111908092 160536980))))) (.spC (.spC (.spC (.spT (.lf 95274979 135611916) (.lf 112398131 160638062)) (.spT (.lf 95694487 135721679) (.lf 112893035 160858019))) (.spC (.spT (.lf 96069211 136010222) (.lf 113335106 161023634)) (.spT (.lf 96269678 136010330) (.lf 113833891 161356158)))) (.spC (.spC (.spT (.lf 96693741 136345382) (.lf 114335324 161579546)) (.spT (.lf 97072190 136470367) (.lf 114782821 161803294))) (.spC (.spT (.lf 97499918 136639498) (.lf 115288586 162084049)) (.spT (.lf 97750648 136797031) (.lf 115852620 162366066)))))) = true) ∧
    (evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 172875127 257079670) (.lf 204889039 305900887)) (.spT (.lf 174912948 257711772) (.lf 207304234 307108484))) (.spC (.spT (.lf 176974932 258552636) (.lf 209748068 308531667)) (.spT (.lf 179061081 259820261) (.lf 212220540 309973943)))) (.spC (.spC (.spT (.lf 180753751 260887697) (.lf 214723713 311632950)) (.spT (.lf 182460117 262401263) (.lf 217254838 313320366))) (.spC (.spT (.lf 184683180 263609547) (.lf 219391620 315029458)) (.spT (.lf 186426642 264727518) (.lf 221977769 316753557))))) = true) ∧
    (evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 332701192 506253503) (.lf 332701192 506253503)) (.lf 394312524 606371917)) (.spT (.lf 341133100 511286111) (.lf 405243961 614180086))) (.spC (.spT (.lf 350620238 518087085) (.lf 416514064 622215601)) (.spT (.lf 358102546 524681934) (.lf 426391868 630447104)))) = true) ∧
    (evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 644962223 1027728959) (.lf 644962223 1027728959)) (.lf 762634315 1242219860)) (.spT (.spC (.lf 678359777 1053008928) (.lf 678359777 1053008928)) (.lf 803981958 1272847744))) = true) ∧
    (evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1236734045 2144001959) (.lf 1236734045 2144001959)) (.spC (.lf 1643331539 3064493508) (.lf 1643331539 3064493508))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 32)) (B.zero)))) = true) :=
  ⟨c4_B5_sub_29, c4_B5_sub_30, c4_B5_sub_31, c4_B5_sub_32, c4_B5_sub_33, c4_B5_sub_34, c4_B5_sub_35, c4_B5_bot_s0_4⟩
