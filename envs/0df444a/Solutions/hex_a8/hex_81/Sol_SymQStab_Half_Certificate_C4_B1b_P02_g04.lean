-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P02_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:43:13.265427+00:00
-- url     : https://prove2.me/submissions/2d373a4d-024c-49da-8524-80f8ad236f45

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
import Definitions.hex_d4.hex_e0.Def_YuHalf_Cert_Data_C4_B1b_Base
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

private theorem c4_B1b_sub_53_p0 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211090094023504074286802403328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12323507 12323507) (.lf 13076048 14167239)) (.spT (.lf 12298731 12298731) (.lf 13050583 14148141))) (.lf 18914748 18914748)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_53_p1 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211090094023504074286802403328, 0, true⟩ ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12274091 12274091) (.lf 13037851 14129688)) (.spT (.lf 12249587 12249587) (.lf 13012461 14104298))) (.lf 18872417 18872417)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_53_p2 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24197665 24197665) (.lf 25691117 27917349)) (.spT (.lf 24160892 24160892) (.lf 25666015 27879697))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_53_p3 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423211128779649731742420393000960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12225217 12225217) (.lf 12987071 14071272)) (.spT (.lf 12200980 12200980) (.lf 12968084 14045956))) (.lf 18830608 18830608)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_53_p4 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211128779649731742420393000960, 0, true⟩ ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12176875 12176875) (.lf 12942737 14022617)) (.spT (.lf 12152901 12152901) (.lf 12917483 13997363))) (.lf 18789313 18789313)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_53_p5 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24124628 24124628) (.lf 25628510 27838533)) (.spT (.lf 24088866 24088866) (.lf 25603483 27800992))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_53_p6 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423211167465275959410553983598592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12129058 12129058) (.lf 12900760 13974094)) (.spT (.lf 12105343 12105343) (.lf 12875563 13948897))) (.lf 18748524 18748524)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_53_p7 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211167465275959410553983598592, 0, true⟩ ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12081756 12081756) (.lf 12850586 13923351)) (.spT (.lf 12058295 12058295) (.lf 12838025 13904508))) (.lf 18708232 18708232)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_53_p8 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24053596 24053596) (.lf 25571163 27761601)) (.spT (.lf 24018810 24018810) (.lf 25546167 27736605))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_53_p9 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423211206150902187078687574196224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12034961 12034961) (.lf 12815445 13874935)) (.spT (.lf 12011751 12011751) (.lf 12790488 13849978))) (.lf 18668430 18668430)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_53_p10 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211206150902187078687574196224, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11988665 11988665) (.lf 12778010 13830657)) (.spT (.lf 11965702 11965702) (.lf 12753125 13805773))) (.lf 18629109 18629109)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_53_p11 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23984502 23984502) (.lf 25521244 27695372)) (.spT (.lf 23950661 23950661) (.lf 25496321 27670449))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_53 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12323507 12323507) (.lf 13076048 14167239)) (.spT (.lf 12298731 12298731) (.lf 13050583 14148141))) (.lf 18914748 18914748)) (.spT (.spC (.spT (.lf 12274091 12274091) (.lf 13037851 14129688)) (.spT (.lf 12249587 12249587) (.lf 13012461 14104298))) (.lf 18872417 18872417))) (.spC (.spT (.lf 24197665 24197665) (.lf 25691117 27917349)) (.spT (.lf 24160892 24160892) (.lf 25666015 27879697)))) (.spT (.spC (.spT (.spC (.spT (.lf 12225217 12225217) (.lf 12987071 14071272)) (.spT (.lf 12200980 12200980) (.lf 12968084 14045956))) (.lf 18830608 18830608)) (.spT (.spC (.spT (.lf 12176875 12176875) (.lf 12942737 14022617)) (.spT (.lf 12152901 12152901) (.lf 12917483 13997363))) (.lf 18789313 18789313))) (.spC (.spT (.lf 24124628 24124628) (.lf 25628510 27838533)) (.spT (.lf 24088866 24088866) (.lf 25603483 27800992))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12129058 12129058) (.lf 12900760 13974094)) (.spT (.lf 12105343 12105343) (.lf 12875563 13948897))) (.lf 18748524 18748524)) (.spT (.spC (.spT (.lf 12081756 12081756) (.lf 12850586 13923351)) (.spT (.lf 12058295 12058295) (.lf 12838025 13904508))) (.lf 18708232 18708232))) (.spC (.spT (.lf 24053596 24053596) (.lf 25571163 27761601)) (.spT (.lf 24018810 24018810) (.lf 25546167 27736605)))) (.spT (.spC (.spT (.spC (.spT (.lf 12034961 12034961) (.lf 12815445 13874935)) (.spT (.lf 12011751 12011751) (.lf 12790488 13849978))) (.lf 18668430 18668430)) (.spT (.spC (.spT (.lf 11988665 11988665) (.lf 12778010 13830657)) (.spT (.lf 11965702 11965702) (.lf 12753125 13805773))) (.lf 18629109 18629109))) (.spC (.spT (.lf 23984502 23984502) (.lf 25521244 27695372)) (.spT (.lf 23950661 23950661) (.lf 25496321 27670449)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211090094023504074286802403328, 0, true⟩) (by decide +kernel) c4_B1b_sub_53_p0 c4_B1b_sub_53_p1) c4_B1b_sub_53_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211128779649731742420393000960, 0, true⟩) (by decide +kernel) c4_B1b_sub_53_p3 c4_B1b_sub_53_p4) c4_B1b_sub_53_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211167465275959410553983598592, 0, true⟩) (by decide +kernel) c4_B1b_sub_53_p6 c4_B1b_sub_53_p7) c4_B1b_sub_53_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211206150902187078687574196224, 0, true⟩) (by decide +kernel) c4_B1b_sub_53_p9 c4_B1b_sub_53_p10) c4_B1b_sub_53_p11)))

private theorem c4_B1b_sub_54_p0 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211244836528414746821164793856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11942861 11942861) (.lf 12728315 13781786)) (.spT (.lf 11920141 11920141) (.lf 12709697 13756962))) (.lf 18590262 18590262)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_54_p1 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211244836528414746821164793856, 0, true⟩ ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11897541 11897541) (.lf 12684874 13735153)) (.spT (.lf 11875059 11875059) (.lf 12666311 13710402))) (.lf 18551881 18551881)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_54_p2 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23917282 23917282) (.lf 25459175 27634247)) (.spT (.lf 23884357 23884357) (.lf 25434337 27596990))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_54_p3 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423211283522154642414954755391488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11852696 11852696) (.lf 12647790 13689872)) (.spT (.lf 11830450 11830450) (.lf 12629263 13665169))) (.lf 18513958 18513958)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_54_p4 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211283522154642414954755391488, 0, true⟩ ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11808320 11808320) (.lf 12604542 13641091)) (.spT (.lf 11786305 11786305) (.lf 12586069 13622618))) (.lf 18476487 18476487)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_54_p5 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23851878 23851878) (.lf 25409462 27560872)) (.spT (.lf 23819838 23819838) (.lf 25384697 27536107))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_54_p6 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423211322207780870083088345989120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11764404 11764404) (.lf 12563455 13598255)) (.spT (.lf 11742617 11742617) (.lf 12551174 13573693))) (.lf 18439460 18439460)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_54_p7 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211322207780870083088345989120, 0, true⟩ ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11720943 11720943) (.lf 12526708 13554554)) (.spT (.lf 11699381 11699381) (.lf 12502194 13530040))) (.lf 18402871 18402871)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_54_p8 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23788231 23788231) (.lf 25352339 27504650)) (.spT (.lf 23757049 23757049) (.lf 25327581 27467512))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_54_p9 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423211360893407097751221936586752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11677929 11677929) (.lf 12493622 13514156)) (.spT (.lf 11656588 11656588) (.lf 12469292 13489825))) (.lf 18366712 18366712)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_54_p10 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211360893407097751221936586752, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11635355 11635355) (.lf 12451127 13467034)) (.spT (.lf 11614231 11614231) (.lf 12432915 13442751))) (.lf 18330977 18330977)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_54_p11 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23726285 23726285) (.lf 25302883 27434353)) (.spT (.lf 23695934 23695934) (.lf 25278185 27409655))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_54 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11942861 11942861) (.lf 12728315 13781786)) (.spT (.lf 11920141 11920141) (.lf 12709697 13756962))) (.lf 18590262 18590262)) (.spT (.spC (.spT (.lf 11897541 11897541) (.lf 12684874 13735153)) (.spT (.lf 11875059 11875059) (.lf 12666311 13710402))) (.lf 18551881 18551881))) (.spC (.spT (.lf 23917282 23917282) (.lf 25459175 27634247)) (.spT (.lf 23884357 23884357) (.lf 25434337 27596990)))) (.spT (.spC (.spT (.spC (.spT (.lf 11852696 11852696) (.lf 12647790 13689872)) (.spT (.lf 11830450 11830450) (.lf 12629263 13665169))) (.lf 18513958 18513958)) (.spT (.spC (.spT (.lf 11808320 11808320) (.lf 12604542 13641091)) (.spT (.lf 11786305 11786305) (.lf 12586069 13622618))) (.lf 18476487 18476487))) (.spC (.spT (.lf 23851878 23851878) (.lf 25409462 27560872)) (.spT (.lf 23819838 23819838) (.lf 25384697 27536107))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11764404 11764404) (.lf 12563455 13598255)) (.spT (.lf 11742617 11742617) (.lf 12551174 13573693))) (.lf 18439460 18439460)) (.spT (.spC (.spT (.lf 11720943 11720943) (.lf 12526708 13554554)) (.spT (.lf 11699381 11699381) (.lf 12502194 13530040))) (.lf 18402871 18402871))) (.spC (.spT (.lf 23788231 23788231) (.lf 25352339 27504650)) (.spT (.lf 23757049 23757049) (.lf 25327581 27467512)))) (.spT (.spC (.spT (.spC (.spT (.lf 11677929 11677929) (.lf 12493622 13514156)) (.spT (.lf 11656588 11656588) (.lf 12469292 13489825))) (.lf 18366712 18366712)) (.spT (.spC (.spT (.lf 11635355 11635355) (.lf 12451127 13467034)) (.spT (.lf 11614231 11614231) (.lf 12432915 13442751))) (.lf 18330977 18330977))) (.spC (.spT (.lf 23726285 23726285) (.lf 25302883 27434353)) (.spT (.lf 23695934 23695934) (.lf 25278185 27409655)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211244836528414746821164793856, 0, true⟩) (by decide +kernel) c4_B1b_sub_54_p0 c4_B1b_sub_54_p1) c4_B1b_sub_54_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211283522154642414954755391488, 0, true⟩) (by decide +kernel) c4_B1b_sub_54_p3 c4_B1b_sub_54_p4) c4_B1b_sub_54_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211322207780870083088345989120, 0, true⟩) (by decide +kernel) c4_B1b_sub_54_p6 c4_B1b_sub_54_p7) c4_B1b_sub_54_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211360893407097751221936586752, 0, true⟩) (by decide +kernel) c4_B1b_sub_54_p9 c4_B1b_sub_54_p10) c4_B1b_sub_54_p11)))

private theorem c4_B1b_sub_55_p0 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211399579033325419355527184384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11593215 11593215) (.lf 12411168 13420966)) (.spT (.lf 11572305 11572305) (.lf 12393006 13402804))) (.lf 18295659 18295659)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_55_p1 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211399579033325419355527184384, 0, true⟩ ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11551501 11551501) (.lf 12374937 13378901)) (.spT (.lf 11530802 11530802) (.lf 12356810 13360773))) (.lf 18260752 18260752)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_55_p2 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23665988 23665988) (.lf 25258650 27382363)) (.spT (.lf 23636442 23636442) (.lf 25234043 27345453))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_55_p3 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423211438264659553087489117782016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11510208 11510208) (.lf 12339708 13340858)) (.spT (.lf 11489717 11489717) (.lf 12315654 13316804))) (.lf 18226249 18226249)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_55_p4 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211438264659553087489117782016, 0, true⟩ ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11469329 11469329) (.lf 12297631 13293416)) (.spT (.lf 11449043 11449043) (.lf 12279643 13275428))) (.lf 18192146 18192146)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_55_p5 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23607289 23607289) (.lf 25201700 27314747)) (.spT (.lf 23578523 23578523) (.lf 25189388 27290124))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_55_p6 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423211476950285780755622708379648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11428858 11428858) (.lf 12261644 13255067)) (.spT (.lf 11408774 11408774) (.lf 12243691 13237114))) (.lf 18158434 18158434)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_55_p7 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211476950285780755622708379648, 0, true⟩ ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11388789 11388789) (.lf 12226640 13213221)) (.spT (.lf 11368904 11368904) (.lf 12208765 13195345))) (.lf 18125109 18125109)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_55_p8 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23550139 23550139) (.lf 25152466 27259147)) (.spT (.lf 23522130 23522130) (.lf 25140190 27234596))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_55_p9 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423211515635912008423756298977280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11349116 11349116) (.lf 12196819 13177978)) (.spT (.lf 11329426 11329426) (.lf 12173043 13154202))) (.lf 18092165 18092165)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_55_p10 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211515635912008423756298977280, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11309833 11309833) (.lf 12155165 13135462)) (.spT (.lf 11290337 11290337) (.lf 12137368 13111733))) (.lf 18059597 18059597)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_55_p11 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23494490 23494490) (.lf 25115567 27208638)) (.spT (.lf 23467215 23467215) (.lf 25091088 27184159))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_55 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11593215 11593215) (.lf 12411168 13420966)) (.spT (.lf 11572305 11572305) (.lf 12393006 13402804))) (.lf 18295659 18295659)) (.spT (.spC (.spT (.lf 11551501 11551501) (.lf 12374937 13378901)) (.spT (.lf 11530802 11530802) (.lf 12356810 13360773))) (.lf 18260752 18260752))) (.spC (.spT (.lf 23665988 23665988) (.lf 25258650 27382363)) (.spT (.lf 23636442 23636442) (.lf 25234043 27345453)))) (.spT (.spC (.spT (.spC (.spT (.lf 11510208 11510208) (.lf 12339708 13340858)) (.spT (.lf 11489717 11489717) (.lf 12315654 13316804))) (.lf 18226249 18226249)) (.spT (.spC (.spT (.lf 11469329 11469329) (.lf 12297631 13293416)) (.spT (.lf 11449043 11449043) (.lf 12279643 13275428))) (.lf 18192146 18192146))) (.spC (.spT (.lf 23607289 23607289) (.lf 25201700 27314747)) (.spT (.lf 23578523 23578523) (.lf 25189388 27290124))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11428858 11428858) (.lf 12261644 13255067)) (.spT (.lf 11408774 11408774) (.lf 12243691 13237114))) (.lf 18158434 18158434)) (.spT (.spC (.spT (.lf 11388789 11388789) (.lf 12226640 13213221)) (.spT (.lf 11368904 11368904) (.lf 12208765 13195345))) (.lf 18125109 18125109))) (.spC (.spT (.lf 23550139 23550139) (.lf 25152466 27259147)) (.spT (.lf 23522130 23522130) (.lf 25140190 27234596)))) (.spT (.spC (.spT (.spC (.spT (.lf 11349116 11349116) (.lf 12196819 13177978)) (.spT (.lf 11329426 11329426) (.lf 12173043 13154202))) (.lf 18092165 18092165)) (.spT (.spC (.spT (.lf 11309833 11309833) (.lf 12155165 13135462)) (.spT (.lf 11290337 11290337) (.lf 12137368 13111733))) (.lf 18059597 18059597))) (.spC (.spT (.lf 23494490 23494490) (.lf 25115567 27208638)) (.spT (.lf 23467215 23467215) (.lf 25091088 27184159)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211399579033325419355527184384, 0, true⟩) (by decide +kernel) c4_B1b_sub_55_p0 c4_B1b_sub_55_p1) c4_B1b_sub_55_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211438264659553087489117782016, 0, true⟩) (by decide +kernel) c4_B1b_sub_55_p3 c4_B1b_sub_55_p4) c4_B1b_sub_55_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211476950285780755622708379648, 0, true⟩) (by decide +kernel) c4_B1b_sub_55_p6 c4_B1b_sub_55_p7) c4_B1b_sub_55_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211515635912008423756298977280, 0, true⟩) (by decide +kernel) c4_B1b_sub_55_p9 c4_B1b_sub_55_p10) c4_B1b_sub_55_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12323507 12323507) (.lf 13076048 14167239)) (.spT (.lf 12298731 12298731) (.lf 13050583 14148141))) (.lf 18914748 18914748)) (.spT (.spC (.spT (.lf 12274091 12274091) (.lf 13037851 14129688)) (.spT (.lf 12249587 12249587) (.lf 13012461 14104298))) (.lf 18872417 18872417))) (.spC (.spT (.lf 24197665 24197665) (.lf 25691117 27917349)) (.spT (.lf 24160892 24160892) (.lf 25666015 27879697)))) (.spT (.spC (.spT (.spC (.spT (.lf 12225217 12225217) (.lf 12987071 14071272)) (.spT (.lf 12200980 12200980) (.lf 12968084 14045956))) (.lf 18830608 18830608)) (.spT (.spC (.spT (.lf 12176875 12176875) (.lf 12942737 14022617)) (.spT (.lf 12152901 12152901) (.lf 12917483 13997363))) (.lf 18789313 18789313))) (.spC (.spT (.lf 24124628 24124628) (.lf 25628510 27838533)) (.spT (.lf 24088866 24088866) (.lf 25603483 27800992))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12129058 12129058) (.lf 12900760 13974094)) (.spT (.lf 12105343 12105343) (.lf 12875563 13948897))) (.lf 18748524 18748524)) (.spT (.spC (.spT (.lf 12081756 12081756) (.lf 12850586 13923351)) (.spT (.lf 12058295 12058295) (.lf 12838025 13904508))) (.lf 18708232 18708232))) (.spC (.spT (.lf 24053596 24053596) (.lf 25571163 27761601)) (.spT (.lf 24018810 24018810) (.lf 25546167 27736605)))) (.spT (.spC (.spT (.spC (.spT (.lf 12034961 12034961) (.lf 12815445 13874935)) (.spT (.lf 12011751 12011751) (.lf 12790488 13849978))) (.lf 18668430 18668430)) (.spT (.spC (.spT (.lf 11988665 11988665) (.lf 12778010 13830657)) (.spT (.lf 11965702 11965702) (.lf 12753125 13805773))) (.lf 18629109 18629109))) (.spC (.spT (.lf 23984502 23984502) (.lf 25521244 27695372)) (.spT (.lf 23950661 23950661) (.lf 25496321 27670449)))))) = true) ∧
    (evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11942861 11942861) (.lf 12728315 13781786)) (.spT (.lf 11920141 11920141) (.lf 12709697 13756962))) (.lf 18590262 18590262)) (.spT (.spC (.spT (.lf 11897541 11897541) (.lf 12684874 13735153)) (.spT (.lf 11875059 11875059) (.lf 12666311 13710402))) (.lf 18551881 18551881))) (.spC (.spT (.lf 23917282 23917282) (.lf 25459175 27634247)) (.spT (.lf 23884357 23884357) (.lf 25434337 27596990)))) (.spT (.spC (.spT (.spC (.spT (.lf 11852696 11852696) (.lf 12647790 13689872)) (.spT (.lf 11830450 11830450) (.lf 12629263 13665169))) (.lf 18513958 18513958)) (.spT (.spC (.spT (.lf 11808320 11808320) (.lf 12604542 13641091)) (.spT (.lf 11786305 11786305) (.lf 12586069 13622618))) (.lf 18476487 18476487))) (.spC (.spT (.lf 23851878 23851878) (.lf 25409462 27560872)) (.spT (.lf 23819838 23819838) (.lf 25384697 27536107))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11764404 11764404) (.lf 12563455 13598255)) (.spT (.lf 11742617 11742617) (.lf 12551174 13573693))) (.lf 18439460 18439460)) (.spT (.spC (.spT (.lf 11720943 11720943) (.lf 12526708 13554554)) (.spT (.lf 11699381 11699381) (.lf 12502194 13530040))) (.lf 18402871 18402871))) (.spC (.spT (.lf 23788231 23788231) (.lf 25352339 27504650)) (.spT (.lf 23757049 23757049) (.lf 25327581 27467512)))) (.spT (.spC (.spT (.spC (.spT (.lf 11677929 11677929) (.lf 12493622 13514156)) (.spT (.lf 11656588 11656588) (.lf 12469292 13489825))) (.lf 18366712 18366712)) (.spT (.spC (.spT (.lf 11635355 11635355) (.lf 12451127 13467034)) (.spT (.lf 11614231 11614231) (.lf 12432915 13442751))) (.lf 18330977 18330977))) (.spC (.spT (.lf 23726285 23726285) (.lf 25302883 27434353)) (.spT (.lf 23695934 23695934) (.lf 25278185 27409655)))))) = true) ∧
    (evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11593215 11593215) (.lf 12411168 13420966)) (.spT (.lf 11572305 11572305) (.lf 12393006 13402804))) (.lf 18295659 18295659)) (.spT (.spC (.spT (.lf 11551501 11551501) (.lf 12374937 13378901)) (.spT (.lf 11530802 11530802) (.lf 12356810 13360773))) (.lf 18260752 18260752))) (.spC (.spT (.lf 23665988 23665988) (.lf 25258650 27382363)) (.spT (.lf 23636442 23636442) (.lf 25234043 27345453)))) (.spT (.spC (.spT (.spC (.spT (.lf 11510208 11510208) (.lf 12339708 13340858)) (.spT (.lf 11489717 11489717) (.lf 12315654 13316804))) (.lf 18226249 18226249)) (.spT (.spC (.spT (.lf 11469329 11469329) (.lf 12297631 13293416)) (.spT (.lf 11449043 11449043) (.lf 12279643 13275428))) (.lf 18192146 18192146))) (.spC (.spT (.lf 23607289 23607289) (.lf 25201700 27314747)) (.spT (.lf 23578523 23578523) (.lf 25189388 27290124))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11428858 11428858) (.lf 12261644 13255067)) (.spT (.lf 11408774 11408774) (.lf 12243691 13237114))) (.lf 18158434 18158434)) (.spT (.spC (.spT (.lf 11388789 11388789) (.lf 12226640 13213221)) (.spT (.lf 11368904 11368904) (.lf 12208765 13195345))) (.lf 18125109 18125109))) (.spC (.spT (.lf 23550139 23550139) (.lf 25152466 27259147)) (.spT (.lf 23522130 23522130) (.lf 25140190 27234596)))) (.spT (.spC (.spT (.spC (.spT (.lf 11349116 11349116) (.lf 12196819 13177978)) (.spT (.lf 11329426 11329426) (.lf 12173043 13154202))) (.lf 18092165 18092165)) (.spT (.spC (.spT (.lf 11309833 11309833) (.lf 12155165 13135462)) (.spT (.lf 11290337 11290337) (.lf 12137368 13111733))) (.lf 18059597 18059597))) (.spC (.spT (.lf 23494490 23494490) (.lf 25115567 27208638)) (.spT (.lf 23467215 23467215) (.lf 25091088 27184159)))))) = true) :=
  ⟨c4_B1b_sub_53, c4_B1b_sub_54, c4_B1b_sub_55⟩
